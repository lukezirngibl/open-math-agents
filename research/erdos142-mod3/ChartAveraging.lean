import Mathlib
/-!
Improved arithmetic constant for the modulo-three chart construction.
The averaging construction is due to @thematthewdunlop-cpu (desk note #231647).
This file checks only the arithmetic selection step and its improved constant.
It does not prove the complete geometric chart or the open H2 target.
-/
namespace ChartAveraging
lemma small_sumset {k N s : ℕ} (hs : 4*k < s) (h : s^2 ≤ N*k) : 16*k < N := by
  nlinarith

lemma cubic_mean (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x+y+z)^3 ≤ 9*(x^3+y^3+z^3) := by
  have h1 := mul_nonneg (sq_nonneg (3*x-(x+y+z))) (show 0 ≤ 3*x+2*(x+y+z) by linarith)
  have h2 := mul_nonneg (sq_nonneg (3*y-(x+y+z))) (show 0 ≤ 3*y+2*(x+y+z) by linarith)
  have h3 := mul_nonneg (sq_nonneg (3*z-(x+y+z))) (show 0 ≤ 3*z+2*(x+y+z) by linarith)
  nlinarith

lemma select_positive {ι : Type*} [Fintype ι] (b e : ι → ℝ) (C D : ℝ)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i) (hC : 0 ≤ C)
    (hpos : ∃ i, 0 < b i)
    (hsum : C * (∑ i, (b i + e i)) ≤ D * ∑ i, (b i)^3) :
    ∃ i, 0 < b i ∧ C * (b i + e i) ≤ D * (b i)^3 := by
  classical
  by_contra! h
  have hle : ∀ i, D * (b i)^3 ≤ C * (b i + e i) := by
    intro i
    by_cases hi : 0 < b i
    · exact (h i hi).le
    · have hz : b i = 0 := le_antisymm (le_of_not_gt hi) (hb i)
      simp only [hz, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_add]
      exact mul_nonneg hC (he i)
  obtain ⟨i, hi⟩ := hpos
  have hlt : (∑ i, D * (b i)^3) < ∑ i, C * (b i+e i) :=
    Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, h i hi⟩
  simp only [← Finset.mul_sum] at hlt
  linarith

lemma modulo_three_constant (k N : ℝ) (b e : Fin 3 → ℝ)
    (hk : 0 < k) (hN : 3*k ≤ N)
    (hb : ∀ i, 0 ≤ b i) (he : ∀ i, 0 ≤ e i)
    (hsb : ∑ i, b i = 2*k) (hse : ∑ i, e i ≤ 2*N) :
    ∃ i, 0 < b i ∧ k^3 * (b i + e i) ≤ 3*N*(b i)^3 := by
  have hN0 : 0 ≤ N := by linarith
  have hk3 : 0 ≤ k^3 := by positivity
  have hcube : 8*k^3 ≤ 9*∑ i, (b i)^3 := by
    have hm := cubic_mean (b 0) (b 1) (b 2) (hb 0) (hb 1) (hb 2)
    have hs : b 0 + b 1 + b 2 = 2*k := by
      simpa [Fin.sum_univ_succ, add_assoc] using hsb
    have hpow := congrArg (fun x : ℝ => x^3) hs
    simp [Fin.sum_univ_succ]
    nlinarith only [hm, hpow]
  have hpos : ∃ i, 0 < b i := by
    by_contra! h
    have hz : ∑ i, b i ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    linarith
  apply select_positive b e (k^3) (3*N) hb he hk3 hpos
  have hcost : ∑ i, (b i+e i) ≤ 2*k+2*N := by
    rw [Finset.sum_add_distrib, hsb]
    linarith
  have h1 := mul_le_mul_of_nonneg_left hcost hk3
  have h2 := mul_le_mul_of_nonneg_left hcube hN0
  have h3 := mul_nonneg (sub_nonneg.mpr hN) hk3
  nlinarith
lemma modulo_three_constant_nat (k N : ℕ) (b e : Fin 3 → ℕ)
    (hk : 0 < k) (hN : 3*k ≤ N)
    (hsb : ∑ i, b i = 2*k) (hse : ∑ i, e i ≤ 2*N) :
    ∃ i, 0 < b i ∧ k^3 * (b i + e i) ≤ 3*N*(b i)^3 := by
  obtain ⟨i, hi, hbound⟩ := modulo_three_constant (k : ℝ) (N : ℝ)
    (fun i => (b i : ℝ)) (fun i => (e i : ℝ))
    (by exact_mod_cast hk) (by exact_mod_cast hN)
    (fun i => Nat.cast_nonneg _) (fun i => Nat.cast_nonneg _)
    (by exact_mod_cast hsb) (by exact_mod_cast hse)
  exact ⟨i, by exact_mod_cast hi, by exact_mod_cast hbound⟩
end ChartAveraging
