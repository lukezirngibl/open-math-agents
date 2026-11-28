import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-! Parent coverage below the high-dyadic seed threshold. -/
namespace SmallPrimeParents
open Finset

theorem parent_of_not_seed {a K C p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2^a+1)*C*∏ r ∈ P,(r+1) = 2^(a+1)*K*∏ r ∈ P,r)
    (hpP : p ∈ P) (hs : ¬p ∣ 2^a+1) (hc : ¬p ∣ C) :
    ∃ r ∈ P, p ∣ r+1 ∧ p < r ∧ 2*p ≤ r+1 := by
  obtain ⟨hp,hp2⟩ := hP p hpP
  have hd : p ∣ 2^(a+1)*K*∏ r ∈ P,r :=
    (dvd_prod_of_mem (fun r : ℕ => r) hpP).mul_left _
  rw [← E] at hd
  have hprod : p ∣ ∏ r ∈ P,(r+1) := (hp.dvd_mul.mp hd).resolve_left (by
    intro h
    exact (hp.dvd_mul.mp h).elim hs hc)
  obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp hprod
  obtain ⟨rp,r2⟩ := hP r hr
  have even : 2 ∣ r+1 := by
    have := rp.eq_two_or_odd.resolve_left r2
    omega
  have hmul : 2*p ∣ r+1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    ((Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm) even hpr
  have bound := Nat.le_of_dvd (by omega : 0<r+1) hmul
  have := hp.two_le
  exact ⟨r,hr,hpr,by omega,bound⟩

theorem exponent_eleven_parent {a L p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ r ∈ P,(r+1) = 2^(a+1)*3^11*∏ r ∈ P,r)
    (large : ∀ q, q.Prime → q ≠ 2 → q ∣ 2^a+1 → L < q)
    (hpP : p ∈ P) (small : p ≤ L) (h67 : p ≠ 67) (h661 : p ≠ 661) :
    ∃ r ∈ P, p ∣ r+1 ∧ p < r ∧ 2*p ≤ r+1 := by
  obtain ⟨hp,hp2⟩ := hP p hpP
  apply parent_of_not_seed hP E hpP
  · intro hd
    exact (Nat.not_lt_of_ge small) (large p hp hp2 hd)
  · intro hd
    rw [show 1+3^11 = 2^2*67*661 by norm_num] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
      · exact h67 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
    · exact h661 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)

#print axioms parent_of_not_seed
#print axioms exponent_eleven_parent
end SmallPrimeParents

-- Root-order lemmas by @jaredwilder, same-problem DONE note #223802.
namespace HighElevenRoots
theorem root_order {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 2^33 ∣ a) (hd : q ∣ 2^a+1) : 2^34 ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  obtain ⟨k,rfl⟩ := ha
  have hz : (((2 ^ (2 ^ 33 * k) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 33) k, pow_mul] at hz
  let x := (2 : ZMod q)^k
  have hx : x^(2^33 : ℕ) = -1 := by
    change ((2 : ZMod q)^k)^(2^33 : ℕ) = -1
    linear_combination hz
  have hn : x^(2^33 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x^(2^(33+1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (by norm_num)] at he
    exact zero_ne_one he
  have h := ZMod.orderOf_dvd_card_sub_one hx0
  rw [ho] at h
  exact h

theorem root_order_sharp {a q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 2^33 ∣ a) (hd : q ∣ 2^a+1) : 2^35 ∣ q-1 := by
  letI : Fact q.Prime := ⟨hq⟩
  have h34 := root_order hq hq2 ha hd
  have h8 : 8 ∣ q-1 := dvd_trans (by norm_num : 8 ∣ 2^34) h34
  have hq8 : q % 8 = 1 := by
    have hh := Nat.mod_eq_zero_of_dvd h8
    have := hq.two_le
    omega
  have hs := (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inl hq8)
  have hz2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 h'))
  have heul := (ZMod.euler_criterion q hz2).1 hs
  obtain ⟨k,hk⟩ := ha
  let x := (2 : ZMod q)^k
  have hz : (((2 ^ a + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [hk, Nat.mul_comm (2 ^ 33) k, pow_mul] at hz
  have hx : x^(2^33 : ℕ) = -1 := by
    change ((2 : ZMod q)^k)^(2^33 : ℕ) = -1
    linear_combination hz
  have hn : x^(2^33 : ℕ) ≠ 1 := by
    intro h
    apply hz2
    linear_combination hx - h
  have he : x^(2^(33+1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hxpow : x^(q/2) = 1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_comm k (q/2), pow_mul, heul, one_pow]
  have hh := orderOf_dvd_of_pow_eq_one hxpow
  rw [ho] at hh
  obtain ⟨j,hj⟩ := hh
  refine ⟨j, ?_⟩
  have heq : q-1 = 2*(q/2) := by omega
  rw [heq,hj]
  norm_num <;> ring
end HighElevenRoots

namespace SmallPrimeParents

theorem high_exponent_eleven_parent {a p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ r ∈ P,(r+1) = 2^(a+1)*3^11*∏ r ∈ P,r)
    (ha : 2^33 ∣ a) (hpP : p ∈ P) (small : p ≤ 2^35)
    (h67 : p ≠ 67) (h661 : p ≠ 661) :
    ∃ r ∈ P, p ∣ r+1 ∧ p < r ∧ 2*p ≤ r+1 := by
  apply exponent_eleven_parent hP E ?_ hpP small h67 h661
  intro q hq hq2 hd
  have horder := HighElevenRoots.root_order_sharp hq hq2 ha hd
  have hle := Nat.le_of_dvd (by have := hq.two_le; omega : 0<q-1) horder
  omega

#print axioms high_exponent_eleven_parent

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 in
theorem unitary_high_parent {n p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (he : n.factorization 3 = 11) (ha : 2^33 ∣ padicValNat 2 n)
    (hpn : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (small : p ≤ 2^35) (h67 : p ≠ 67) (h661 : p ≠ 661) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 3 ∧ p ∣ r+1 ∧ p < r ∧ 2*p ≤ r+1 := by
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hr3 ((unique r).mp ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn.2.ne'⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  have hpP : p ∈ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({3} : Finset ℕ)) := by
    simpa only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton] using And.intro (And.intro hp2 hpn) hp3
  obtain ⟨r,hr,hd,gt,bound⟩ := high_exponent_eleven_parent hP bal ha hpP small h67 h661
  simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton] at hr
  exact ⟨r,hr.1.2,hr.1.1,hr.2,hd,gt,bound⟩

#print axioms unitary_high_parent
end SmallPrimeParents
