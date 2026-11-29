import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
/-! A budget obstruction for the one structurally surviving seed below 10^15. -/
namespace HighElevenBudgetObstruction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem budget_conflict {a : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (sub : T ⊆ P) (cost : 3^12 ∣ ∏ p ∈ T,(p+1)) : False := by
  have np : ¬3 ∣ ∏ p ∈ P,p := by
    intro h
    obtain ⟨p,hp,hd⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp hd
    exact h3 (eq.symm ▸ hp)
  have co : Nat.Coprime 3 (2^(a+1)*∏ p ∈ P,p) :=
    Nat.prime_three.coprime_iff_not_dvd.mpr (fun h => (Nat.prime_three.dvd_mul.mp h).elim
      (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)) np)
  have cop : Nat.Coprime (3^12) (2^(a+1)*∏ p ∈ P,p) := co.pow_left 12
  have dp := cost.trans (Finset.prod_dvd_prod_of_subset T P (fun p : ℕ => p+1) sub)
  have all : 3^12 ∣ (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) := dp.mul_left _
  rw [E] at all
  have small : 3^12 ∣ 3^11 := cop.dvd_of_dvd_mul_left (by
    simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using all)
  norm_num at small

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem no_seed_900981059485697 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 900981059485697) (hd : 900981059485697 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,_,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have hqP := seed 900981059485697 hq (by decide) (by decide) hd
  have h61031 := child 61031 (by norm_num) (by decide) (by decide) 900981059485697 hqP (by decide)
  have h820148831 := child 820148831 (by norm_num) (by decide) (by decide) 900981059485697 hqP (by decide)
  have h2543 := child 2543 (by norm_num) (by decide) (by decide) 61031 h61031 (by decide)
  have h71 := child 71 (by norm_num) (by decide) (by decide) 820148831 h820148831 (by decide)
  have h2111 := child 2111 (by norm_num) (by decide) (by decide) 820148831 h820148831 (by decide)
  have h53 := child 53 (by norm_num) (by decide) (by decide) 2543 h2543 (by decide)
  apply budget_conflict hP h3 E (T:={900981059485697,61031,820148831,2543,71,2111,53})
  · intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  · decide +kernel

#print axioms budget_conflict
#print axioms no_seed_900981059485697
end HighElevenBudgetObstruction
