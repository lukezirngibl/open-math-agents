import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
/-! Certified exclusion of every possible charged seed prime at most 10^14. -/
namespace HighElevenSeedBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem core_members {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) :
    67 ∈ P ∧ 661 ∈ P ∧ 17 ∈ P ∧ 331 ∈ P ∧ 83 ∈ P ∧ 7 ∈ P := by
  obtain ⟨child,_,_,_,_,_,core,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have h67 := core 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := core 661 (by norm_num) (by decide) (by decide) (by decide)
  have h17 := child 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  have h331 := child 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := child 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := child 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  exact ⟨h67,h661,h17,h331,h83,h7⟩
theorem prime_103837 : Nat.Prime 103837 := by
  refine lucas_primality 103837 (5 : ZMod 103837) ?_ (fun r hr hd => ?_)
  · rw [show 103837-1 = 103836 by norm_num]
    reduce_mod_char
  · have e : 103837-1 = [2^2,3^1,17^1,509^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (103837-1)/2 = 51918 by norm_num]
      have h2 : (5 : ZMod 103837)^51918 = ((103836 : ℕ) : ZMod 103837) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (103837-1)/3 = 34612 by norm_num]
      have h2 : (5 : ZMod 103837)^34612 = ((37124 : ℕ) : ZMod 103837) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (103837-1)/17 = 6108 by norm_num]
      have h2 : (5 : ZMod 103837)^6108 = ((41450 : ℕ) : ZMod 103837) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (103837-1)/509 = 204 by norm_num]
      have h2 : (5 : ZMod 103837)^204 = ((15126 : ℕ) : ZMod 103837) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_116993 : Nat.Prime 116993 := by
  refine lucas_primality 116993 (3 : ZMod 116993) ?_ (fun r hr hd => ?_)
  · rw [show 116993-1 = 116992 by norm_num]
    reduce_mod_char
  · have e : 116993-1 = [2^8,457^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (116993-1)/2 = 58496 by norm_num]
      have h2 : (3 : ZMod 116993)^58496 = ((116992 : ℕ) : ZMod 116993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (116993-1)/457 = 256 by norm_num]
      have h2 : (3 : ZMod 116993)^256 = ((91398 : ℕ) : ZMod 116993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_266369 : Nat.Prime 266369 := by
  refine lucas_primality 266369 (3 : ZMod 266369) ?_ (fun r hr hd => ?_)
  · rw [show 266369-1 = 266368 by norm_num]
    reduce_mod_char
  · have e : 266369-1 = [2^7,2081^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (266369-1)/2 = 133184 by norm_num]
      have h2 : (3 : ZMod 266369)^133184 = ((266368 : ℕ) : ZMod 266369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (266369-1)/2081 = 128 by norm_num]
      have h2 : (3 : ZMod 266369)^128 = ((101482 : ℕ) : ZMod 266369) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_271771 : Nat.Prime 271771 := by
  refine lucas_primality 271771 (3 : ZMod 271771) ?_ (fun r hr hd => ?_)
  · rw [show 271771-1 = 271770 by norm_num]
    reduce_mod_char
  · have e : 271771-1 = [2^1,3^1,5^1,9059^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (271771-1)/2 = 135885 by norm_num]
      have h2 : (3 : ZMod 271771)^135885 = ((271770 : ℕ) : ZMod 271771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (271771-1)/3 = 90590 by norm_num]
      have h2 : (3 : ZMod 271771)^90590 = ((147416 : ℕ) : ZMod 271771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (271771-1)/5 = 54354 by norm_num]
      have h2 : (3 : ZMod 271771)^54354 = ((177752 : ℕ) : ZMod 271771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (271771-1)/9059 = 30 by norm_num]
      have h2 : (3 : ZMod 271771)^30 = ((242584 : ℕ) : ZMod 271771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_275357 : Nat.Prime 275357 := by
  refine lucas_primality 275357 (2 : ZMod 275357) ?_ (fun r hr hd => ?_)
  · rw [show 275357-1 = 275356 by norm_num]
    reduce_mod_char
  · have e : 275357-1 = [2^2,23^1,41^1,73^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (275357-1)/2 = 137678 by norm_num]
      have h2 : (2 : ZMod 275357)^137678 = ((275356 : ℕ) : ZMod 275357) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (275357-1)/23 = 11972 by norm_num]
      have h2 : (2 : ZMod 275357)^11972 = ((111634 : ℕ) : ZMod 275357) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (275357-1)/41 = 6716 by norm_num]
      have h2 : (2 : ZMod 275357)^6716 = ((194705 : ℕ) : ZMod 275357) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (275357-1)/73 = 3772 by norm_num]
      have h2 : (2 : ZMod 275357)^3772 = ((86415 : ℕ) : ZMod 275357) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_302833 : Nat.Prime 302833 := by
  refine lucas_primality 302833 (5 : ZMod 302833) ?_ (fun r hr hd => ?_)
  · rw [show 302833-1 = 302832 by norm_num]
    reduce_mod_char
  · have e : 302833-1 = [2^4,3^3,701^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (302833-1)/2 = 151416 by norm_num]
      have h2 : (5 : ZMod 302833)^151416 = ((302832 : ℕ) : ZMod 302833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (302833-1)/3 = 100944 by norm_num]
      have h2 : (5 : ZMod 302833)^100944 = ((258102 : ℕ) : ZMod 302833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (302833-1)/701 = 432 by norm_num]
      have h2 : (5 : ZMod 302833)^432 = ((126399 : ℕ) : ZMod 302833) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_321779 : Nat.Prime 321779 := by
  refine lucas_primality 321779 (2 : ZMod 321779) ?_ (fun r hr hd => ?_)
  · rw [show 321779-1 = 321778 by norm_num]
    reduce_mod_char
  · have e : 321779-1 = [2^1,349^1,461^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (321779-1)/2 = 160889 by norm_num]
      have h2 : (2 : ZMod 321779)^160889 = ((321778 : ℕ) : ZMod 321779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (321779-1)/349 = 922 by norm_num]
      have h2 : (2 : ZMod 321779)^922 = ((26433 : ℕ) : ZMod 321779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (321779-1)/461 = 698 by norm_num]
      have h2 : (2 : ZMod 321779)^698 = ((105072 : ℕ) : ZMod 321779) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_483829 : Nat.Prime 483829 := by
  refine lucas_primality 483829 (2 : ZMod 483829) ?_ (fun r hr hd => ?_)
  · rw [show 483829-1 = 483828 by norm_num]
    reduce_mod_char
  · have e : 483829-1 = [2^2,3^1,23^1,1753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (483829-1)/2 = 241914 by norm_num]
      have h2 : (2 : ZMod 483829)^241914 = ((483828 : ℕ) : ZMod 483829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (483829-1)/3 = 161276 by norm_num]
      have h2 : (2 : ZMod 483829)^161276 = ((5251 : ℕ) : ZMod 483829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (483829-1)/23 = 21036 by norm_num]
      have h2 : (2 : ZMod 483829)^21036 = ((210532 : ℕ) : ZMod 483829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (483829-1)/1753 = 276 by norm_num]
      have h2 : (2 : ZMod 483829)^276 = ((12294 : ℕ) : ZMod 483829) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_569603 : Nat.Prime 569603 := by
  refine lucas_primality 569603 (5 : ZMod 569603) ?_ (fun r hr hd => ?_)
  · rw [show 569603-1 = 569602 by norm_num]
    reduce_mod_char
  · have e : 569603-1 = [2^1,11^1,17^1,1523^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (569603-1)/2 = 284801 by norm_num]
      have h2 : (5 : ZMod 569603)^284801 = ((569602 : ℕ) : ZMod 569603) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (569603-1)/11 = 51782 by norm_num]
      have h2 : (5 : ZMod 569603)^51782 = ((251021 : ℕ) : ZMod 569603) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (569603-1)/17 = 33506 by norm_num]
      have h2 : (5 : ZMod 569603)^33506 = ((68719 : ℕ) : ZMod 569603) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (569603-1)/1523 = 374 by norm_num]
      have h2 : (5 : ZMod 569603)^374 = ((342624 : ℕ) : ZMod 569603) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1799929 : Nat.Prime 1799929 := by
  refine lucas_primality 1799929 (11 : ZMod 1799929) ?_ (fun r hr hd => ?_)
  · rw [show 1799929-1 = 1799928 by norm_num]
    reduce_mod_char
  · have e : 1799929-1 = [2^3,3^3,13^1,641^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1799929-1)/2 = 899964 by norm_num]
      have h2 : (11 : ZMod 1799929)^899964 = ((1799928 : ℕ) : ZMod 1799929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1799929-1)/3 = 599976 by norm_num]
      have h2 : (11 : ZMod 1799929)^599976 = ((1657395 : ℕ) : ZMod 1799929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1799929-1)/13 = 138456 by norm_num]
      have h2 : (11 : ZMod 1799929)^138456 = ((560526 : ℕ) : ZMod 1799929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1799929-1)/641 = 2808 by norm_num]
      have h2 : (11 : ZMod 1799929)^2808 = ((1748687 : ℕ) : ZMod 1799929) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_6915463 : Nat.Prime 6915463 := by
  refine lucas_primality 6915463 (5 : ZMod 6915463) ?_ (fun r hr hd => ?_)
  · rw [show 6915463-1 = 6915462 by norm_num]
    reduce_mod_char
  · have e : 6915463-1 = [2^1,3^1,971^1,1187^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6915463-1)/2 = 3457731 by norm_num]
      have h2 : (5 : ZMod 6915463)^3457731 = ((6915462 : ℕ) : ZMod 6915463) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6915463-1)/3 = 2305154 by norm_num]
      have h2 : (5 : ZMod 6915463)^2305154 = ((2072653 : ℕ) : ZMod 6915463) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6915463-1)/971 = 7122 by norm_num]
      have h2 : (5 : ZMod 6915463)^7122 = ((4136436 : ℕ) : ZMod 6915463) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6915463-1)/1187 = 5826 by norm_num]
      have h2 : (5 : ZMod 6915463)^5826 = ((5625956 : ℕ) : ZMod 6915463) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_13546619 : Nat.Prime 13546619 := by
  refine lucas_primality 13546619 (2 : ZMod 13546619) ?_ (fun r hr hd => ?_)
  · rw [show 13546619-1 = 13546618 by norm_num]
    reduce_mod_char
  · have e : 13546619-1 = [2^1,1973^1,3433^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (13546619-1)/2 = 6773309 by norm_num]
      have h2 : (2 : ZMod 13546619)^6773309 = ((13546618 : ℕ) : ZMod 13546619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (13546619-1)/1973 = 6866 by norm_num]
      have h2 : (2 : ZMod 13546619)^6866 = ((11004084 : ℕ) : ZMod 13546619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (13546619-1)/3433 = 3946 by norm_num]
      have h2 : (2 : ZMod 13546619)^3946 = ((6241311 : ℕ) : ZMod 13546619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_15309997 : Nat.Prime 15309997 := by
  refine lucas_primality 15309997 (2 : ZMod 15309997) ?_ (fun r hr hd => ?_)
  · rw [show 15309997-1 = 15309996 by norm_num]
    reduce_mod_char
  · have e : 15309997-1 = [2^2,3^1,13^1,17^1,23^1,251^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/2 = 7654998 by norm_num]
      have h2 : (2 : ZMod 15309997)^7654998 = ((15309996 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/3 = 5103332 by norm_num]
      have h2 : (2 : ZMod 15309997)^5103332 = ((12077771 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/13 = 1177692 by norm_num]
      have h2 : (2 : ZMod 15309997)^1177692 = ((2201070 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/17 = 900588 by norm_num]
      have h2 : (2 : ZMod 15309997)^900588 = ((5612640 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/23 = 665652 by norm_num]
      have h2 : (2 : ZMod 15309997)^665652 = ((3083065 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (15309997-1)/251 = 60996 by norm_num]
      have h2 : (2 : ZMod 15309997)^60996 = ((14900355 : ℕ) : ZMod 15309997) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_812167 : Nat.Prime 812167 := by
  refine lucas_primality 812167 (3 : ZMod 812167) ?_ (fun r hr hd => ?_)
  · rw [show 812167-1 = 812166 by norm_num]
    reduce_mod_char
  · have e : 812167-1 = [2^1,3^1,223^1,607^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (812167-1)/2 = 406083 by norm_num]
      have h2 : (3 : ZMod 812167)^406083 = ((812166 : ℕ) : ZMod 812167) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (812167-1)/3 = 270722 by norm_num]
      have h2 : (3 : ZMod 812167)^270722 = ((783540 : ℕ) : ZMod 812167) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (812167-1)/223 = 3642 by norm_num]
      have h2 : (3 : ZMod 812167)^3642 = ((148854 : ℕ) : ZMod 812167) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (812167-1)/607 = 1338 by norm_num]
      have h2 : (3 : ZMod 812167)^1338 = ((163851 : ℕ) : ZMod 812167) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8121671 : Nat.Prime 8121671 := by
  refine lucas_primality 8121671 (19 : ZMod 8121671) ?_ (fun r hr hd => ?_)
  · rw [show 8121671-1 = 8121670 by norm_num]
    reduce_mod_char
  · have e : 8121671-1 = [2^1,5^1,812167^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8121671-1)/2 = 4060835 by norm_num]
      have h2 : (19 : ZMod 8121671)^4060835 = ((8121670 : ℕ) : ZMod 8121671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8121671-1)/5 = 1624334 by norm_num]
      have h2 : (19 : ZMod 8121671)^1624334 = ((1942051 : ℕ) : ZMod 8121671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_812167).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8121671-1)/812167 = 10 by norm_num]
      have h2 : (19 : ZMod 8121671)^10 = ((576559 : ℕ) : ZMod 8121671) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_16243343 : Nat.Prime 16243343 := by
  refine lucas_primality 16243343 (5 : ZMod 16243343) ?_ (fun r hr hd => ?_)
  · rw [show 16243343-1 = 16243342 by norm_num]
    reduce_mod_char
  · have e : 16243343-1 = [2^1,8121671^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (16243343-1)/2 = 8121671 by norm_num]
      have h2 : (5 : ZMod 16243343)^8121671 = ((16243342 : ℕ) : ZMod 16243343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_8121671).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (16243343-1)/8121671 = 2 by norm_num]
      have h2 : (5 : ZMod 16243343)^2 = ((25 : ℕ) : ZMod 16243343) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2656721 : Nat.Prime 2656721 := by
  refine lucas_primality 2656721 (6 : ZMod 2656721) ?_ (fun r hr hd => ?_)
  · rw [show 2656721-1 = 2656720 by norm_num]
    reduce_mod_char
  · have e : 2656721-1 = [2^4,5^1,11^1,3019^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2656721-1)/2 = 1328360 by norm_num]
      have h2 : (6 : ZMod 2656721)^1328360 = ((2656720 : ℕ) : ZMod 2656721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2656721-1)/5 = 531344 by norm_num]
      have h2 : (6 : ZMod 2656721)^531344 = ((468755 : ℕ) : ZMod 2656721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2656721-1)/11 = 241520 by norm_num]
      have h2 : (6 : ZMod 2656721)^241520 = ((921216 : ℕ) : ZMod 2656721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2656721-1)/3019 = 880 by norm_num]
      have h2 : (6 : ZMod 2656721)^880 = ((1765785 : ℕ) : ZMod 2656721) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5313443 : Nat.Prime 5313443 := by
  refine lucas_primality 5313443 (2 : ZMod 5313443) ?_ (fun r hr hd => ?_)
  · rw [show 5313443-1 = 5313442 by norm_num]
    reduce_mod_char
  · have e : 5313443-1 = [2^1,2656721^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5313443-1)/2 = 2656721 by norm_num]
      have h2 : (2 : ZMod 5313443)^2656721 = ((5313442 : ℕ) : ZMod 5313443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_2656721).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5313443-1)/2656721 = 2 by norm_num]
      have h2 : (2 : ZMod 5313443)^2 = ((4 : ℕ) : ZMod 5313443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_31880659 : Nat.Prime 31880659 := by
  refine lucas_primality 31880659 (2 : ZMod 31880659) ?_ (fun r hr hd => ?_)
  · rw [show 31880659-1 = 31880658 by norm_num]
    reduce_mod_char
  · have e : 31880659-1 = [2^1,3^1,5313443^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (31880659-1)/2 = 15940329 by norm_num]
      have h2 : (2 : ZMod 31880659)^15940329 = ((31880658 : ℕ) : ZMod 31880659) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (31880659-1)/3 = 10626886 by norm_num]
      have h2 : (2 : ZMod 31880659)^10626886 = ((28545714 : ℕ) : ZMod 31880659) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_5313443).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (31880659-1)/5313443 = 6 by norm_num]
      have h2 : (2 : ZMod 31880659)^6 = ((64 : ℕ) : ZMod 31880659) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1825711 : Nat.Prime 1825711 := by
  refine lucas_primality 1825711 (3 : ZMod 1825711) ?_ (fun r hr hd => ?_)
  · rw [show 1825711-1 = 1825710 by norm_num]
    reduce_mod_char
  · have e : 1825711-1 = [2^1,3^1,5^1,19^1,3203^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1825711-1)/2 = 912855 by norm_num]
      have h2 : (3 : ZMod 1825711)^912855 = ((1825710 : ℕ) : ZMod 1825711) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1825711-1)/3 = 608570 by norm_num]
      have h2 : (3 : ZMod 1825711)^608570 = ((1359245 : ℕ) : ZMod 1825711) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1825711-1)/5 = 365142 by norm_num]
      have h2 : (3 : ZMod 1825711)^365142 = ((1524062 : ℕ) : ZMod 1825711) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1825711-1)/19 = 96090 by norm_num]
      have h2 : (3 : ZMod 1825711)^96090 = ((1824453 : ℕ) : ZMod 1825711) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1825711-1)/3203 = 570 by norm_num]
      have h2 : (3 : ZMod 1825711)^570 = ((194227 : ℕ) : ZMod 1825711) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_18257111 : Nat.Prime 18257111 := by
  refine lucas_primality 18257111 (11 : ZMod 18257111) ?_ (fun r hr hd => ?_)
  · rw [show 18257111-1 = 18257110 by norm_num]
    reduce_mod_char
  · have e : 18257111-1 = [2^1,5^1,1825711^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (18257111-1)/2 = 9128555 by norm_num]
      have h2 : (11 : ZMod 18257111)^9128555 = ((18257110 : ℕ) : ZMod 18257111) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (18257111-1)/5 = 3651422 by norm_num]
      have h2 : (11 : ZMod 18257111)^3651422 = ((10631154 : ℕ) : ZMod 18257111) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1825711).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (18257111-1)/1825711 = 10 by norm_num]
      have h2 : (11 : ZMod 18257111)^10 = ((12326981 : ℕ) : ZMod 18257111) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_36514223 : Nat.Prime 36514223 := by
  refine lucas_primality 36514223 (5 : ZMod 36514223) ?_ (fun r hr hd => ?_)
  · rw [show 36514223-1 = 36514222 by norm_num]
    reduce_mod_char
  · have e : 36514223-1 = [2^1,18257111^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (36514223-1)/2 = 18257111 by norm_num]
      have h2 : (5 : ZMod 36514223)^18257111 = ((36514222 : ℕ) : ZMod 36514223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_18257111).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (36514223-1)/18257111 = 2 by norm_num]
      have h2 : (5 : ZMod 36514223)^2 = ((25 : ℕ) : ZMod 36514223) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_51916849 : Nat.Prime 51916849 := by
  refine lucas_primality 51916849 (7 : ZMod 51916849) ?_ (fun r hr hd => ?_)
  · rw [show 51916849-1 = 51916848 by norm_num]
    reduce_mod_char
  · have e : 51916849-1 = [2^4,3^1,617^1,1753^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (51916849-1)/2 = 25958424 by norm_num]
      have h2 : (7 : ZMod 51916849)^25958424 = ((51916848 : ℕ) : ZMod 51916849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (51916849-1)/3 = 17305616 by norm_num]
      have h2 : (7 : ZMod 51916849)^17305616 = ((40790918 : ℕ) : ZMod 51916849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (51916849-1)/617 = 84144 by norm_num]
      have h2 : (7 : ZMod 51916849)^84144 = ((45860454 : ℕ) : ZMod 51916849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (51916849-1)/1753 = 29616 by norm_num]
      have h2 : (7 : ZMod 51916849)^29616 = ((6035893 : ℕ) : ZMod 51916849) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_60214309 : Nat.Prime 60214309 := by
  refine lucas_primality 60214309 (2 : ZMod 60214309) ?_ (fun r hr hd => ?_)
  · rw [show 60214309-1 = 60214308 by norm_num]
    reduce_mod_char
  · have e : 60214309-1 = [2^2,3^1,7^1,11^1,65167^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (60214309-1)/2 = 30107154 by norm_num]
      have h2 : (2 : ZMod 60214309)^30107154 = ((60214308 : ℕ) : ZMod 60214309) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (60214309-1)/3 = 20071436 by norm_num]
      have h2 : (2 : ZMod 60214309)^20071436 = ((4548407 : ℕ) : ZMod 60214309) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (60214309-1)/7 = 8602044 by norm_num]
      have h2 : (2 : ZMod 60214309)^8602044 = ((39570302 : ℕ) : ZMod 60214309) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (60214309-1)/11 = 5474028 by norm_num]
      have h2 : (2 : ZMod 60214309)^5474028 = ((35839953 : ℕ) : ZMod 60214309) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (60214309-1)/65167 = 924 by norm_num]
      have h2 : (2 : ZMod 60214309)^924 = ((8141371 : ℕ) : ZMod 60214309) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4592999 : Nat.Prime 4592999 := by
  refine lucas_primality 4592999 (11 : ZMod 4592999) ?_ (fun r hr hd => ?_)
  · rw [show 4592999-1 = 4592998 by norm_num]
    reduce_mod_char
  · have e : 4592999-1 = [2^1,113^1,20323^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4592999-1)/2 = 2296499 by norm_num]
      have h2 : (11 : ZMod 4592999)^2296499 = ((4592998 : ℕ) : ZMod 4592999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4592999-1)/113 = 40646 by norm_num]
      have h2 : (11 : ZMod 4592999)^40646 = ((4172128 : ℕ) : ZMod 4592999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4592999-1)/20323 = 226 by norm_num]
      have h2 : (11 : ZMod 4592999)^226 = ((2515514 : ℕ) : ZMod 4592999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_91859981 : Nat.Prime 91859981 := by
  refine lucas_primality 91859981 (3 : ZMod 91859981) ?_ (fun r hr hd => ?_)
  · rw [show 91859981-1 = 91859980 by norm_num]
    reduce_mod_char
  · have e : 91859981-1 = [2^2,5^1,4592999^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (91859981-1)/2 = 45929990 by norm_num]
      have h2 : (3 : ZMod 91859981)^45929990 = ((91859980 : ℕ) : ZMod 91859981) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (91859981-1)/5 = 18371996 by norm_num]
      have h2 : (3 : ZMod 91859981)^18371996 = ((18547033 : ℕ) : ZMod 91859981) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_4592999).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (91859981-1)/4592999 = 20 by norm_num]
      have h2 : (3 : ZMod 91859981)^20 = ((87965104 : ℕ) : ZMod 91859981) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_305243 : Nat.Prime 305243 := by
  refine lucas_primality 305243 (2 : ZMod 305243) ?_ (fun r hr hd => ?_)
  · rw [show 305243-1 = 305242 by norm_num]
    reduce_mod_char
  · have e : 305243-1 = [2^1,7^1,21803^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (305243-1)/2 = 152621 by norm_num]
      have h2 : (2 : ZMod 305243)^152621 = ((305242 : ℕ) : ZMod 305243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (305243-1)/7 = 43606 by norm_num]
      have h2 : (2 : ZMod 305243)^43606 = ((221119 : ℕ) : ZMod 305243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (305243-1)/21803 = 14 by norm_num]
      have h2 : (2 : ZMod 305243)^14 = ((16384 : ℕ) : ZMod 305243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_178261913 : Nat.Prime 178261913 := by
  refine lucas_primality 178261913 (3 : ZMod 178261913) ?_ (fun r hr hd => ?_)
  · rw [show 178261913-1 = 178261912 by norm_num]
    reduce_mod_char
  · have e : 178261913-1 = [2^3,73^1,305243^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (178261913-1)/2 = 89130956 by norm_num]
      have h2 : (3 : ZMod 178261913)^89130956 = ((178261912 : ℕ) : ZMod 178261913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (178261913-1)/73 = 2441944 by norm_num]
      have h2 : (3 : ZMod 178261913)^2441944 = ((67587703 : ℕ) : ZMod 178261913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_305243).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (178261913-1)/305243 = 584 by norm_num]
      have h2 : (3 : ZMod 178261913)^584 = ((32909460 : ℕ) : ZMod 178261913) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_713047651 : Nat.Prime 713047651 := by
  refine lucas_primality 713047651 (3 : ZMod 713047651) ?_ (fun r hr hd => ?_)
  · rw [show 713047651-1 = 713047650 by norm_num]
    reduce_mod_char
  · have e : 713047651-1 = [2^1,3^1,5^2,7^1,29^1,23417^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/2 = 356523825 by norm_num]
      have h2 : (3 : ZMod 713047651)^356523825 = ((713047650 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/3 = 237682550 by norm_num]
      have h2 : (3 : ZMod 713047651)^237682550 = ((492217719 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/5 = 142609530 by norm_num]
      have h2 : (3 : ZMod 713047651)^142609530 = ((426941090 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/7 = 101863950 by norm_num]
      have h2 : (3 : ZMod 713047651)^101863950 = ((248921329 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/29 = 24587850 by norm_num]
      have h2 : (3 : ZMod 713047651)^24587850 = ((539422205 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (713047651-1)/23417 = 30450 by norm_num]
      have h2 : (3 : ZMod 713047651)^30450 = ((76788354 : ℕ) : ZMod 713047651) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_8902657 : Nat.Prime 8902657 := by
  refine lucas_primality 8902657 (10 : ZMod 8902657) ?_ (fun r hr hd => ?_)
  · rw [show 8902657-1 = 8902656 by norm_num]
    reduce_mod_char
  · have e : 8902657-1 = [2^11,3^3,7^1,23^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8902657-1)/2 = 4451328 by norm_num]
      have h2 : (10 : ZMod 8902657)^4451328 = ((8902656 : ℕ) : ZMod 8902657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8902657-1)/3 = 2967552 by norm_num]
      have h2 : (10 : ZMod 8902657)^2967552 = ((719376 : ℕ) : ZMod 8902657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8902657-1)/7 = 1271808 by norm_num]
      have h2 : (10 : ZMod 8902657)^1271808 = ((5389254 : ℕ) : ZMod 8902657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (8902657-1)/23 = 387072 by norm_num]
      have h2 : (10 : ZMod 8902657)^387072 = ((2076407 : ℕ) : ZMod 8902657) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_35610629 : Nat.Prime 35610629 := by
  refine lucas_primality 35610629 (2 : ZMod 35610629) ?_ (fun r hr hd => ?_)
  · rw [show 35610629-1 = 35610628 by norm_num]
    reduce_mod_char
  · have e : 35610629-1 = [2^2,8902657^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (35610629-1)/2 = 17805314 by norm_num]
      have h2 : (2 : ZMod 35610629)^17805314 = ((35610628 : ℕ) : ZMod 35610629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_8902657).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (35610629-1)/8902657 = 4 by norm_num]
      have h2 : (2 : ZMod 35610629)^4 = ((16 : ℕ) : ZMod 35610629) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_71221259 : Nat.Prime 71221259 := by
  refine lucas_primality 71221259 (2 : ZMod 71221259) ?_ (fun r hr hd => ?_)
  · rw [show 71221259-1 = 71221258 by norm_num]
    reduce_mod_char
  · have e : 71221259-1 = [2^1,35610629^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (71221259-1)/2 = 35610629 by norm_num]
      have h2 : (2 : ZMod 71221259)^35610629 = ((71221258 : ℕ) : ZMod 71221259) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_35610629).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (71221259-1)/35610629 = 2 by norm_num]
      have h2 : (2 : ZMod 71221259)^2 = ((4 : ℕ) : ZMod 71221259) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2136637771 : Nat.Prime 2136637771 := by
  refine lucas_primality 2136637771 (3 : ZMod 2136637771) ?_ (fun r hr hd => ?_)
  · rw [show 2136637771-1 = 2136637770 by norm_num]
    reduce_mod_char
  · have e : 2136637771-1 = [2^1,3^1,5^1,71221259^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2136637771-1)/2 = 1068318885 by norm_num]
      have h2 : (3 : ZMod 2136637771)^1068318885 = ((2136637770 : ℕ) : ZMod 2136637771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2136637771-1)/3 = 712212590 by norm_num]
      have h2 : (3 : ZMod 2136637771)^712212590 = ((1865688261 : ℕ) : ZMod 2136637771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2136637771-1)/5 = 427327554 by norm_num]
      have h2 : (3 : ZMod 2136637771)^427327554 = ((448695963 : ℕ) : ZMod 2136637771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_71221259).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2136637771-1)/71221259 = 30 by norm_num]
      have h2 : (3 : ZMod 2136637771)^30 = ((443205547 : ℕ) : ZMod 2136637771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_242633 : Nat.Prime 242633 := by
  refine lucas_primality 242633 (3 : ZMod 242633) ?_ (fun r hr hd => ?_)
  · rw [show 242633-1 = 242632 by norm_num]
    reduce_mod_char
  · have e : 242633-1 = [2^3,13^1,2333^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (242633-1)/2 = 121316 by norm_num]
      have h2 : (3 : ZMod 242633)^121316 = ((242632 : ℕ) : ZMod 242633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (242633-1)/13 = 18664 by norm_num]
      have h2 : (3 : ZMod 242633)^18664 = ((9784 : ℕ) : ZMod 242633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (242633-1)/2333 = 104 by norm_num]
      have h2 : (3 : ZMod 242633)^104 = ((178934 : ℕ) : ZMod 242633) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2714092739 : Nat.Prime 2714092739 := by
  refine lucas_primality 2714092739 (6 : ZMod 2714092739) ?_ (fun r hr hd => ?_)
  · rw [show 2714092739-1 = 2714092738 by norm_num]
    reduce_mod_char
  · have e : 2714092739-1 = [2^1,7^1,17^1,47^1,242633^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2714092739-1)/2 = 1357046369 by norm_num]
      have h2 : (6 : ZMod 2714092739)^1357046369 = ((2714092738 : ℕ) : ZMod 2714092739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2714092739-1)/7 = 387727534 by norm_num]
      have h2 : (6 : ZMod 2714092739)^387727534 = ((422236879 : ℕ) : ZMod 2714092739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2714092739-1)/17 = 159652514 by norm_num]
      have h2 : (6 : ZMod 2714092739)^159652514 = ((1583657240 : ℕ) : ZMod 2714092739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2714092739-1)/47 = 57746654 by norm_num]
      have h2 : (6 : ZMod 2714092739)^57746654 = ((1140568326 : ℕ) : ZMod 2714092739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_242633).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2714092739-1)/242633 = 11186 by norm_num]
      have h2 : (6 : ZMod 2714092739)^11186 = ((1630013990 : ℕ) : ZMod 2714092739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3429029573 : Nat.Prime 3429029573 := by
  refine lucas_primality 3429029573 (2 : ZMod 3429029573) ?_ (fun r hr hd => ?_)
  · rw [show 3429029573-1 = 3429029572 by norm_num]
    reduce_mod_char
  · have e : 3429029573-1 = [2^2,47^1,2609^1,6991^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3429029573-1)/2 = 1714514786 by norm_num]
      have h2 : (2 : ZMod 3429029573)^1714514786 = ((3429029572 : ℕ) : ZMod 3429029573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3429029573-1)/47 = 72958076 by norm_num]
      have h2 : (2 : ZMod 3429029573)^72958076 = ((268277876 : ℕ) : ZMod 3429029573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3429029573-1)/2609 = 1314308 by norm_num]
      have h2 : (2 : ZMod 3429029573)^1314308 = ((789904953 : ℕ) : ZMod 3429029573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3429029573-1)/6991 = 490492 by norm_num]
      have h2 : (2 : ZMod 3429029573)^490492 = ((2736364382 : ℕ) : ZMod 3429029573) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2853937 : Nat.Prime 2853937 := by
  refine lucas_primality 2853937 (10 : ZMod 2853937) ?_ (fun r hr hd => ?_)
  · rw [show 2853937-1 = 2853936 by norm_num]
    reduce_mod_char
  · have e : 2853937-1 = [2^4,3^2,19819^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2853937-1)/2 = 1426968 by norm_num]
      have h2 : (10 : ZMod 2853937)^1426968 = ((2853936 : ℕ) : ZMod 2853937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2853937-1)/3 = 951312 by norm_num]
      have h2 : (10 : ZMod 2853937)^951312 = ((1449172 : ℕ) : ZMod 2853937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2853937-1)/19819 = 144 by norm_num]
      have h2 : (10 : ZMod 2853937)^144 = ((522507 : ℕ) : ZMod 2853937) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11415749 : Nat.Prime 11415749 := by
  refine lucas_primality 11415749 (2 : ZMod 11415749) ?_ (fun r hr hd => ?_)
  · rw [show 11415749-1 = 11415748 by norm_num]
    reduce_mod_char
  · have e : 11415749-1 = [2^2,2853937^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11415749-1)/2 = 5707874 by norm_num]
      have h2 : (2 : ZMod 11415749)^5707874 = ((11415748 : ℕ) : ZMod 11415749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_2853937).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11415749-1)/2853937 = 4 by norm_num]
      have h2 : (2 : ZMod 11415749)^4 = ((16 : ℕ) : ZMod 11415749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3516050693 : Nat.Prime 3516050693 := by
  refine lucas_primality 3516050693 (2 : ZMod 3516050693) ?_ (fun r hr hd => ?_)
  · rw [show 3516050693-1 = 3516050692 by norm_num]
    reduce_mod_char
  · have e : 3516050693-1 = [2^2,7^1,11^1,11415749^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3516050693-1)/2 = 1758025346 by norm_num]
      have h2 : (2 : ZMod 3516050693)^1758025346 = ((3516050692 : ℕ) : ZMod 3516050693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3516050693-1)/7 = 502292956 by norm_num]
      have h2 : (2 : ZMod 3516050693)^502292956 = ((3130885866 : ℕ) : ZMod 3516050693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3516050693-1)/11 = 319640972 by norm_num]
      have h2 : (2 : ZMod 3516050693)^319640972 = ((1190763225 : ℕ) : ZMod 3516050693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_11415749).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3516050693-1)/11415749 = 308 by norm_num]
      have h2 : (2 : ZMod 3516050693)^308 = ((708778631 : ℕ) : ZMod 3516050693) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4171148419 : Nat.Prime 4171148419 := by
  refine lucas_primality 4171148419 (19 : ZMod 4171148419) ?_ (fun r hr hd => ?_)
  · rw [show 4171148419-1 = 4171148418 by norm_num]
    reduce_mod_char
  · have e : 4171148419-1 = [2^1,3^1,139^1,1801^1,2777^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4171148419-1)/2 = 2085574209 by norm_num]
      have h2 : (19 : ZMod 4171148419)^2085574209 = ((4171148418 : ℕ) : ZMod 4171148419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4171148419-1)/3 = 1390382806 by norm_num]
      have h2 : (19 : ZMod 4171148419)^1390382806 = ((895062468 : ℕ) : ZMod 4171148419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4171148419-1)/139 = 30008262 by norm_num]
      have h2 : (19 : ZMod 4171148419)^30008262 = ((2748336082 : ℕ) : ZMod 4171148419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4171148419-1)/1801 = 2316018 by norm_num]
      have h2 : (19 : ZMod 4171148419)^2316018 = ((3110472747 : ℕ) : ZMod 4171148419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4171148419-1)/2777 = 1502034 by norm_num]
      have h2 : (19 : ZMod 4171148419)^1502034 = ((3434582127 : ℕ) : ZMod 4171148419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1489613 : Nat.Prime 1489613 := by
  refine lucas_primality 1489613 (2 : ZMod 1489613) ?_ (fun r hr hd => ?_)
  · rw [show 1489613-1 = 1489612 by norm_num]
    reduce_mod_char
  · have e : 1489613-1 = [2^2,31^1,41^1,293^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1489613-1)/2 = 744806 by norm_num]
      have h2 : (2 : ZMod 1489613)^744806 = ((1489612 : ℕ) : ZMod 1489613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1489613-1)/31 = 48052 by norm_num]
      have h2 : (2 : ZMod 1489613)^48052 = ((190187 : ℕ) : ZMod 1489613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1489613-1)/41 = 36332 by norm_num]
      have h2 : (2 : ZMod 1489613)^36332 = ((666640 : ℕ) : ZMod 1489613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1489613-1)/293 = 5084 by norm_num]
      have h2 : (2 : ZMod 1489613)^5084 = ((749696 : ℕ) : ZMod 1489613) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_9402437257 : Nat.Prime 9402437257 := by
  refine lucas_primality 9402437257 (5 : ZMod 9402437257) ?_ (fun r hr hd => ?_)
  · rw [show 9402437257-1 = 9402437256 by norm_num]
    reduce_mod_char
  · have e : 9402437257-1 = [2^3,3^1,263^1,1489613^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9402437257-1)/2 = 4701218628 by norm_num]
      have h2 : (5 : ZMod 9402437257)^4701218628 = ((9402437256 : ℕ) : ZMod 9402437257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9402437257-1)/3 = 3134145752 by norm_num]
      have h2 : (5 : ZMod 9402437257)^3134145752 = ((2899770738 : ℕ) : ZMod 9402437257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9402437257-1)/263 = 35750712 by norm_num]
      have h2 : (5 : ZMod 9402437257)^35750712 = ((827537409 : ℕ) : ZMod 9402437257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1489613).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9402437257-1)/1489613 = 6312 by norm_num]
      have h2 : (5 : ZMod 9402437257)^6312 = ((8046474532 : ℕ) : ZMod 9402437257) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4163699 : Nat.Prime 4163699 := by
  refine lucas_primality 4163699 (2 : ZMod 4163699) ?_ (fun r hr hd => ?_)
  · rw [show 4163699-1 = 4163698 by norm_num]
    reduce_mod_char
  · have e : 4163699-1 = [2^1,7^1,11^1,19^1,1423^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4163699-1)/2 = 2081849 by norm_num]
      have h2 : (2 : ZMod 4163699)^2081849 = ((4163698 : ℕ) : ZMod 4163699) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4163699-1)/7 = 594814 by norm_num]
      have h2 : (2 : ZMod 4163699)^594814 = ((2842108 : ℕ) : ZMod 4163699) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4163699-1)/11 = 378518 by norm_num]
      have h2 : (2 : ZMod 4163699)^378518 = ((2387057 : ℕ) : ZMod 4163699) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4163699-1)/19 = 219142 by norm_num]
      have h2 : (2 : ZMod 4163699)^219142 = ((3489980 : ℕ) : ZMod 4163699) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4163699-1)/1423 = 2926 by norm_num]
      have h2 : (2 : ZMod 4163699)^2926 = ((1462808 : ℕ) : ZMod 4163699) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_12366186031 : Nat.Prime 12366186031 := by
  refine lucas_primality 12366186031 (3 : ZMod 12366186031) ?_ (fun r hr hd => ?_)
  · rw [show 12366186031-1 = 12366186030 by norm_num]
    reduce_mod_char
  · have e : 12366186031-1 = [2^1,3^3,5^1,11^1,4163699^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (12366186031-1)/2 = 6183093015 by norm_num]
      have h2 : (3 : ZMod 12366186031)^6183093015 = ((12366186030 : ℕ) : ZMod 12366186031) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (12366186031-1)/3 = 4122062010 by norm_num]
      have h2 : (3 : ZMod 12366186031)^4122062010 = ((1651159415 : ℕ) : ZMod 12366186031) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (12366186031-1)/5 = 2473237206 by norm_num]
      have h2 : (3 : ZMod 12366186031)^2473237206 = ((12155626874 : ℕ) : ZMod 12366186031) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (12366186031-1)/11 = 1124198730 by norm_num]
      have h2 : (3 : ZMod 12366186031)^1124198730 = ((6137834324 : ℕ) : ZMod 12366186031) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_4163699).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (12366186031-1)/4163699 = 2970 by norm_num]
      have h2 : (3 : ZMod 12366186031)^2970 = ((11422435919 : ℕ) : ZMod 12366186031) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_49175066417 : Nat.Prime 49175066417 := by
  refine lucas_primality 49175066417 (3 : ZMod 49175066417) ?_ (fun r hr hd => ?_)
  · rw [show 49175066417-1 = 49175066416 by norm_num]
    reduce_mod_char
  · have e : 49175066417-1 = [2^4,7^2,823^1,76213^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (49175066417-1)/2 = 24587533208 by norm_num]
      have h2 : (3 : ZMod 49175066417)^24587533208 = ((49175066416 : ℕ) : ZMod 49175066417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (49175066417-1)/7 = 7025009488 by norm_num]
      have h2 : (3 : ZMod 49175066417)^7025009488 = ((5537062239 : ℕ) : ZMod 49175066417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (49175066417-1)/823 = 59750992 by norm_num]
      have h2 : (3 : ZMod 49175066417)^59750992 = ((40681307475 : ℕ) : ZMod 49175066417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (49175066417-1)/76213 = 645232 by norm_num]
      have h2 : (3 : ZMod 49175066417)^645232 = ((42614086656 : ℕ) : ZMod 49175066417) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_2207519 : Nat.Prime 2207519 := by
  refine lucas_primality 2207519 (19 : ZMod 2207519) ?_ (fun r hr hd => ?_)
  · rw [show 2207519-1 = 2207518 by norm_num]
    reduce_mod_char
  · have e : 2207519-1 = [2^1,17^1,64927^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2207519-1)/2 = 1103759 by norm_num]
      have h2 : (19 : ZMod 2207519)^1103759 = ((2207518 : ℕ) : ZMod 2207519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2207519-1)/17 = 129854 by norm_num]
      have h2 : (19 : ZMod 2207519)^129854 = ((1235699 : ℕ) : ZMod 2207519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (2207519-1)/64927 = 34 by norm_num]
      have h2 : (19 : ZMod 2207519)^34 = ((1140835 : ℕ) : ZMod 2207519) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_176252731999 : Nat.Prime 176252731999 := by
  refine lucas_primality 176252731999 (3 : ZMod 176252731999) ?_ (fun r hr hd => ?_)
  · rw [show 176252731999-1 = 176252731998 by norm_num]
    reduce_mod_char
  · have e : 176252731999-1 = [2^1,3^1,7^1,1901^1,2207519^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (176252731999-1)/2 = 88126365999 by norm_num]
      have h2 : (3 : ZMod 176252731999)^88126365999 = ((176252731998 : ℕ) : ZMod 176252731999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (176252731999-1)/3 = 58750910666 by norm_num]
      have h2 : (3 : ZMod 176252731999)^58750910666 = ((157042146069 : ℕ) : ZMod 176252731999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (176252731999-1)/7 = 25178961714 by norm_num]
      have h2 : (3 : ZMod 176252731999)^25178961714 = ((163020563717 : ℕ) : ZMod 176252731999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (176252731999-1)/1901 = 92715798 by norm_num]
      have h2 : (3 : ZMod 176252731999)^92715798 = ((13527792340 : ℕ) : ZMod 176252731999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_2207519).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (176252731999-1)/2207519 = 79842 by norm_num]
      have h2 : (3 : ZMod 176252731999)^79842 = ((138090724614 : ℕ) : ZMod 176252731999) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1659451 : Nat.Prime 1659451 := by
  refine lucas_primality 1659451 (2 : ZMod 1659451) ?_ (fun r hr hd => ?_)
  · rw [show 1659451-1 = 1659450 by norm_num]
    reduce_mod_char
  · have e : 1659451-1 = [2^1,3^1,5^2,13^1,23^1,37^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/2 = 829725 by norm_num]
      have h2 : (2 : ZMod 1659451)^829725 = ((1659450 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/3 = 553150 by norm_num]
      have h2 : (2 : ZMod 1659451)^553150 = ((63775 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/5 = 331890 by norm_num]
      have h2 : (2 : ZMod 1659451)^331890 = ((329211 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/13 = 127650 by norm_num]
      have h2 : (2 : ZMod 1659451)^127650 = ((1372969 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/23 = 72150 by norm_num]
      have h2 : (2 : ZMod 1659451)^72150 = ((361724 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1659451-1)/37 = 44850 by norm_num]
      have h2 : (2 : ZMod 1659451)^44850 = ((499409 : ℕ) : ZMod 1659451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_188576692739 : Nat.Prime 188576692739 := by
  refine lucas_primality 188576692739 (2 : ZMod 188576692739) ?_ (fun r hr hd => ?_)
  · rw [show 188576692739-1 = 188576692738 by norm_num]
    reduce_mod_char
  · have e : 188576692739-1 = [2^1,7^1,1659451^1,8117^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (188576692739-1)/2 = 94288346369 by norm_num]
      have h2 : (2 : ZMod 188576692739)^94288346369 = ((188576692738 : ℕ) : ZMod 188576692739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (188576692739-1)/7 = 26939527534 by norm_num]
      have h2 : (2 : ZMod 188576692739)^26939527534 = ((109592028444 : ℕ) : ZMod 188576692739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1659451).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (188576692739-1)/1659451 = 113638 by norm_num]
      have h2 : (2 : ZMod 188576692739)^113638 = ((103617900782 : ℕ) : ZMod 188576692739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (188576692739-1)/8117 = 23232314 by norm_num]
      have h2 : (2 : ZMod 188576692739)^23232314 = ((65943126899 : ℕ) : ZMod 188576692739) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_282036185771 : Nat.Prime 282036185771 := by
  refine lucas_primality 282036185771 (2 : ZMod 282036185771) ?_ (fun r hr hd => ?_)
  · rw [show 282036185771-1 = 282036185770 by norm_num]
    reduce_mod_char
  · have e : 282036185771-1 = [2^1,5^1,47^1,67^1,1801^1,4973^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/2 = 141018092885 by norm_num]
      have h2 : (2 : ZMod 282036185771)^141018092885 = ((282036185770 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/5 = 56407237154 by norm_num]
      have h2 : (2 : ZMod 282036185771)^56407237154 = ((223141273221 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/47 = 6000769910 by norm_num]
      have h2 : (2 : ZMod 282036185771)^6000769910 = ((47336364120 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/67 = 4209495310 by norm_num]
      have h2 : (2 : ZMod 282036185771)^4209495310 = ((132739497767 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/1801 = 156599770 by norm_num]
      have h2 : (2 : ZMod 282036185771)^156599770 = ((214956696702 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (282036185771-1)/4973 = 56713490 by norm_num]
      have h2 : (2 : ZMod 282036185771)^56713490 = ((36511686600 : ℕ) : ZMod 282036185771) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_134921 : Nat.Prime 134921 := by
  refine lucas_primality 134921 (3 : ZMod 134921) ?_ (fun r hr hd => ?_)
  · rw [show 134921-1 = 134920 by norm_num]
    reduce_mod_char
  · have e : 134921-1 = [2^3,5^1,3373^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (134921-1)/2 = 67460 by norm_num]
      have h2 : (3 : ZMod 134921)^67460 = ((134920 : ℕ) : ZMod 134921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (134921-1)/5 = 26984 by norm_num]
      have h2 : (3 : ZMod 134921)^26984 = ((105087 : ℕ) : ZMod 134921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (134921-1)/3373 = 40 by norm_num]
      have h2 : (3 : ZMod 134921)^40 = ((129097 : ℕ) : ZMod 134921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_304651619 : Nat.Prime 304651619 := by
  refine lucas_primality 304651619 (2 : ZMod 304651619) ?_ (fun r hr hd => ?_)
  · rw [show 304651619-1 = 304651618 by norm_num]
    reduce_mod_char
  · have e : 304651619-1 = [2^1,1129^1,134921^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (304651619-1)/2 = 152325809 by norm_num]
      have h2 : (2 : ZMod 304651619)^152325809 = ((304651618 : ℕ) : ZMod 304651619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (304651619-1)/1129 = 269842 by norm_num]
      have h2 : (2 : ZMod 304651619)^269842 = ((53568464 : ℕ) : ZMod 304651619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_134921).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (304651619-1)/134921 = 2258 by norm_num]
      have h2 : (2 : ZMod 304651619)^2258 = ((214159086 : ℕ) : ZMod 304651619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_393609891749 : Nat.Prime 393609891749 := by
  refine lucas_primality 393609891749 (3 : ZMod 393609891749) ?_ (fun r hr hd => ?_)
  · rw [show 393609891749-1 = 393609891748 by norm_num]
    reduce_mod_char
  · have e : 393609891749-1 = [2^2,17^1,19^1,304651619^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (393609891749-1)/2 = 196804945874 by norm_num]
      have h2 : (3 : ZMod 393609891749)^196804945874 = ((393609891748 : ℕ) : ZMod 393609891749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (393609891749-1)/17 = 23153523044 by norm_num]
      have h2 : (3 : ZMod 393609891749)^23153523044 = ((74305600323 : ℕ) : ZMod 393609891749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (393609891749-1)/19 = 20716310092 by norm_num]
      have h2 : (3 : ZMod 393609891749)^20716310092 = ((79769869855 : ℕ) : ZMod 393609891749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_304651619).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (393609891749-1)/304651619 = 1292 by norm_num]
      have h2 : (3 : ZMod 393609891749)^1292 = ((63309815651 : ℕ) : ZMod 393609891749) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_196201 : Nat.Prime 196201 := by
  refine lucas_primality 196201 (7 : ZMod 196201) ?_ (fun r hr hd => ?_)
  · rw [show 196201-1 = 196200 by norm_num]
    reduce_mod_char
  · have e : 196201-1 = [2^3,3^2,5^2,109^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (196201-1)/2 = 98100 by norm_num]
      have h2 : (7 : ZMod 196201)^98100 = ((196200 : ℕ) : ZMod 196201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (196201-1)/3 = 65400 by norm_num]
      have h2 : (7 : ZMod 196201)^65400 = ((36069 : ℕ) : ZMod 196201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (196201-1)/5 = 39240 by norm_num]
      have h2 : (7 : ZMod 196201)^39240 = ((2433 : ℕ) : ZMod 196201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (196201-1)/109 = 1800 by norm_num]
      have h2 : (7 : ZMod 196201)^1800 = ((113690 : ℕ) : ZMod 196201) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1177207 : Nat.Prime 1177207 := by
  refine lucas_primality 1177207 (3 : ZMod 1177207) ?_ (fun r hr hd => ?_)
  · rw [show 1177207-1 = 1177206 by norm_num]
    reduce_mod_char
  · have e : 1177207-1 = [2^1,3^1,196201^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1177207-1)/2 = 588603 by norm_num]
      have h2 : (3 : ZMod 1177207)^588603 = ((1177206 : ℕ) : ZMod 1177207) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1177207-1)/3 = 392402 by norm_num]
      have h2 : (3 : ZMod 1177207)^392402 = ((91184 : ℕ) : ZMod 1177207) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_196201).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1177207-1)/196201 = 6 by norm_num]
      have h2 : (3 : ZMod 1177207)^6 = ((729 : ℕ) : ZMod 1177207) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_548550209033 : Nat.Prime 548550209033 := by
  refine lucas_primality 548550209033 (3 : ZMod 548550209033) ?_ (fun r hr hd => ?_)
  · rw [show 548550209033-1 = 548550209032 by norm_num]
    reduce_mod_char
  · have e : 548550209033-1 = [2^3,7^1,53^1,157^1,1177207^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (548550209033-1)/2 = 274275104516 by norm_num]
      have h2 : (3 : ZMod 548550209033)^274275104516 = ((548550209032 : ℕ) : ZMod 548550209033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (548550209033-1)/7 = 78364315576 by norm_num]
      have h2 : (3 : ZMod 548550209033)^78364315576 = ((101499891601 : ℕ) : ZMod 548550209033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (548550209033-1)/53 = 10350003944 by norm_num]
      have h2 : (3 : ZMod 548550209033)^10350003944 = ((464873849328 : ℕ) : ZMod 548550209033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (548550209033-1)/157 = 3493950376 by norm_num]
      have h2 : (3 : ZMod 548550209033)^3493950376 = ((179467895321 : ℕ) : ZMod 548550209033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1177207).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (548550209033-1)/1177207 = 465976 by norm_num]
      have h2 : (3 : ZMod 548550209033)^465976 = ((46235932473 : ℕ) : ZMod 548550209033) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_367841 : Nat.Prime 367841 := by
  refine lucas_primality 367841 (3 : ZMod 367841) ?_ (fun r hr hd => ?_)
  · rw [show 367841-1 = 367840 by norm_num]
    reduce_mod_char
  · have e : 367841-1 = [2^5,5^1,11^2,19^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (367841-1)/2 = 183920 by norm_num]
      have h2 : (3 : ZMod 367841)^183920 = ((367840 : ℕ) : ZMod 367841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (367841-1)/5 = 73568 by norm_num]
      have h2 : (3 : ZMod 367841)^73568 = ((135422 : ℕ) : ZMod 367841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (367841-1)/11 = 33440 by norm_num]
      have h2 : (3 : ZMod 367841)^33440 = ((365810 : ℕ) : ZMod 367841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (367841-1)/19 = 19360 by norm_num]
      have h2 : (3 : ZMod 367841)^19360 = ((278144 : ℕ) : ZMod 367841) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_684919943 : Nat.Prime 684919943 := by
  refine lucas_primality 684919943 (5 : ZMod 684919943) ?_ (fun r hr hd => ?_)
  · rw [show 684919943-1 = 684919942 by norm_num]
    reduce_mod_char
  · have e : 684919943-1 = [2^1,7^2,19^1,367841^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (684919943-1)/2 = 342459971 by norm_num]
      have h2 : (5 : ZMod 684919943)^342459971 = ((684919942 : ℕ) : ZMod 684919943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (684919943-1)/7 = 97845706 by norm_num]
      have h2 : (5 : ZMod 684919943)^97845706 = ((283977284 : ℕ) : ZMod 684919943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (684919943-1)/19 = 36048418 by norm_num]
      have h2 : (5 : ZMod 684919943)^36048418 = ((438957421 : ℕ) : ZMod 684919943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_367841).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (684919943-1)/367841 = 1862 by norm_num]
      have h2 : (5 : ZMod 684919943)^1862 = ((246692516 : ℕ) : ZMod 684919943) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1057516391993 : Nat.Prime 1057516391993 := by
  refine lucas_primality 1057516391993 (3 : ZMod 1057516391993) ?_ (fun r hr hd => ?_)
  · rw [show 1057516391993-1 = 1057516391992 by norm_num]
    reduce_mod_char
  · have e : 1057516391993-1 = [2^3,193^1,684919943^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1057516391993-1)/2 = 528758195996 by norm_num]
      have h2 : (3 : ZMod 1057516391993)^528758195996 = ((1057516391992 : ℕ) : ZMod 1057516391993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1057516391993-1)/193 = 5479359544 by norm_num]
      have h2 : (3 : ZMod 1057516391993)^5479359544 = ((623547490515 : ℕ) : ZMod 1057516391993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_684919943).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1057516391993-1)/684919943 = 1544 by norm_num]
      have h2 : (3 : ZMod 1057516391993)^1544 = ((898647973430 : ℕ) : ZMod 1057516391993) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1128144743083 : Nat.Prime 1128144743083 := by
  refine lucas_primality 1128144743083 (3 : ZMod 1128144743083) ?_ (fun r hr hd => ?_)
  · rw [show 1128144743083-1 = 1128144743082 by norm_num]
    reduce_mod_char
  · have e : 1128144743083-1 = [2^1,3^2,7^1,229^1,2729^1,14327^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/2 = 564072371541 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^564072371541 = ((1128144743082 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/3 = 376048247694 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^376048247694 = ((24611675863 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/7 = 161163534726 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^161163534726 = ((925794971897 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/229 = 4926396258 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^4926396258 = ((962634668769 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/2729 = 413391258 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^413391258 = ((895108623421 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1128144743083-1)/14327 = 78742566 by norm_num]
      have h2 : (3 : ZMod 1128144743083)^78742566 = ((756927491582 : ℕ) : ZMod 1128144743083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_855419 : Nat.Prime 855419 := by
  refine lucas_primality 855419 (2 : ZMod 855419) ?_ (fun r hr hd => ?_)
  · rw [show 855419-1 = 855418 by norm_num]
    reduce_mod_char
  · have e : 855419-1 = [2^1,19^1,22511^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (855419-1)/2 = 427709 by norm_num]
      have h2 : (2 : ZMod 855419)^427709 = ((855418 : ℕ) : ZMod 855419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (855419-1)/19 = 45022 by norm_num]
      have h2 : (2 : ZMod 855419)^45022 = ((92169 : ℕ) : ZMod 855419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (855419-1)/22511 = 38 by norm_num]
      have h2 : (2 : ZMod 855419)^38 = ((131741 : ℕ) : ZMod 855419) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_220698103 : Nat.Prime 220698103 := by
  refine lucas_primality 220698103 (5 : ZMod 220698103) ?_ (fun r hr hd => ?_)
  · rw [show 220698103-1 = 220698102 by norm_num]
    reduce_mod_char
  · have e : 220698103-1 = [2^1,3^1,43^1,855419^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (220698103-1)/2 = 110349051 by norm_num]
      have h2 : (5 : ZMod 220698103)^110349051 = ((220698102 : ℕ) : ZMod 220698103) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (220698103-1)/3 = 73566034 by norm_num]
      have h2 : (5 : ZMod 220698103)^73566034 = ((109150109 : ℕ) : ZMod 220698103) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (220698103-1)/43 = 5132514 by norm_num]
      have h2 : (5 : ZMod 220698103)^5132514 = ((209863589 : ℕ) : ZMod 220698103) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_855419).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (220698103-1)/855419 = 258 by norm_num]
      have h2 : (5 : ZMod 220698103)^258 = ((63375116 : ℕ) : ZMod 220698103) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4855358267 : Nat.Prime 4855358267 := by
  refine lucas_primality 4855358267 (2 : ZMod 4855358267) ?_ (fun r hr hd => ?_)
  · rw [show 4855358267-1 = 4855358266 by norm_num]
    reduce_mod_char
  · have e : 4855358267-1 = [2^1,11^1,220698103^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4855358267-1)/2 = 2427679133 by norm_num]
      have h2 : (2 : ZMod 4855358267)^2427679133 = ((4855358266 : ℕ) : ZMod 4855358267) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4855358267-1)/11 = 441396206 by norm_num]
      have h2 : (2 : ZMod 4855358267)^441396206 = ((4516835074 : ℕ) : ZMod 4855358267) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_220698103).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4855358267-1)/220698103 = 22 by norm_num]
      have h2 : (2 : ZMod 4855358267)^22 = ((4194304 : ℕ) : ZMod 4855358267) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1699375393451 : Nat.Prime 1699375393451 := by
  refine lucas_primality 1699375393451 (6 : ZMod 1699375393451) ?_ (fun r hr hd => ?_)
  · rw [show 1699375393451-1 = 1699375393450 by norm_num]
    reduce_mod_char
  · have e : 1699375393451-1 = [2^1,5^2,7^1,4855358267^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1699375393451-1)/2 = 849687696725 by norm_num]
      have h2 : (6 : ZMod 1699375393451)^849687696725 = ((1699375393450 : ℕ) : ZMod 1699375393451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1699375393451-1)/5 = 339875078690 by norm_num]
      have h2 : (6 : ZMod 1699375393451)^339875078690 = ((1164936846573 : ℕ) : ZMod 1699375393451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1699375393451-1)/7 = 242767913350 by norm_num]
      have h2 : (6 : ZMod 1699375393451)^242767913350 = ((746438738719 : ℕ) : ZMod 1699375393451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_4855358267).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1699375393451-1)/4855358267 = 350 by norm_num]
      have h2 : (6 : ZMod 1699375393451)^350 = ((125706858079 : ℕ) : ZMod 1699375393451) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_648293 : Nat.Prime 648293 := by
  refine lucas_primality 648293 (2 : ZMod 648293) ?_ (fun r hr hd => ?_)
  · rw [show 648293-1 = 648292 by norm_num]
    reduce_mod_char
  · have e : 648293-1 = [2^2,41^1,59^1,67^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (648293-1)/2 = 324146 by norm_num]
      have h2 : (2 : ZMod 648293)^324146 = ((648292 : ℕ) : ZMod 648293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (648293-1)/41 = 15812 by norm_num]
      have h2 : (2 : ZMod 648293)^15812 = ((188887 : ℕ) : ZMod 648293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (648293-1)/59 = 10988 by norm_num]
      have h2 : (2 : ZMod 648293)^10988 = ((23084 : ℕ) : ZMod 648293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (648293-1)/67 = 9676 by norm_num]
      have h2 : (2 : ZMod 648293)^9676 = ((584828 : ℕ) : ZMod 648293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1296587 : Nat.Prime 1296587 := by
  refine lucas_primality 1296587 (2 : ZMod 1296587) ?_ (fun r hr hd => ?_)
  · rw [show 1296587-1 = 1296586 by norm_num]
    reduce_mod_char
  · have e : 1296587-1 = [2^1,648293^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1296587-1)/2 = 648293 by norm_num]
      have h2 : (2 : ZMod 1296587)^648293 = ((1296586 : ℕ) : ZMod 1296587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_648293).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1296587-1)/648293 = 2 by norm_num]
      have h2 : (2 : ZMod 1296587)^2 = ((4 : ℕ) : ZMod 1296587) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_733868243 : Nat.Prime 733868243 := by
  refine lucas_primality 733868243 (2 : ZMod 733868243) ?_ (fun r hr hd => ?_)
  · rw [show 733868243-1 = 733868242 by norm_num]
    reduce_mod_char
  · have e : 733868243-1 = [2^1,283^1,1296587^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (733868243-1)/2 = 366934121 by norm_num]
      have h2 : (2 : ZMod 733868243)^366934121 = ((733868242 : ℕ) : ZMod 733868243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (733868243-1)/283 = 2593174 by norm_num]
      have h2 : (2 : ZMod 733868243)^2593174 = ((229579519 : ℕ) : ZMod 733868243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1296587).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (733868243-1)/1296587 = 566 by norm_num]
      have h2 : (2 : ZMod 733868243)^566 = ((106447470 : ℕ) : ZMod 733868243) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3086649830059 : Nat.Prime 3086649830059 := by
  refine lucas_primality 3086649830059 (3 : ZMod 3086649830059) ?_ (fun r hr hd => ?_)
  · rw [show 3086649830059-1 = 3086649830058 by norm_num]
    reduce_mod_char
  · have e : 3086649830059-1 = [2^1,3^1,701^1,733868243^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3086649830059-1)/2 = 1543324915029 by norm_num]
      have h2 : (3 : ZMod 3086649830059)^1543324915029 = ((3086649830058 : ℕ) : ZMod 3086649830059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3086649830059-1)/3 = 1028883276686 by norm_num]
      have h2 : (3 : ZMod 3086649830059)^1028883276686 = ((3018492932451 : ℕ) : ZMod 3086649830059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3086649830059-1)/701 = 4403209458 by norm_num]
      have h2 : (3 : ZMod 3086649830059)^4403209458 = ((2857858350986 : ℕ) : ZMod 3086649830059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_733868243).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (3086649830059-1)/733868243 = 4206 by norm_num]
      have h2 : (3 : ZMod 3086649830059)^4206 = ((564195034678 : ℕ) : ZMod 3086649830059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_118589 : Nat.Prime 118589 := by
  refine lucas_primality 118589 (2 : ZMod 118589) ?_ (fun r hr hd => ?_)
  · rw [show 118589-1 = 118588 by norm_num]
    reduce_mod_char
  · have e : 118589-1 = [2^2,23^1,1289^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (118589-1)/2 = 59294 by norm_num]
      have h2 : (2 : ZMod 118589)^59294 = ((118588 : ℕ) : ZMod 118589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (118589-1)/23 = 5156 by norm_num]
      have h2 : (2 : ZMod 118589)^5156 = ((34563 : ℕ) : ZMod 118589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (118589-1)/1289 = 92 by norm_num]
      have h2 : (2 : ZMod 118589)^92 = ((94223 : ℕ) : ZMod 118589) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_226397 : Nat.Prime 226397 := by
  refine lucas_primality 226397 (2 : ZMod 226397) ?_ (fun r hr hd => ?_)
  · rw [show 226397-1 = 226396 by norm_num]
    reduce_mod_char
  · have e : 226397-1 = [2^2,56599^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (226397-1)/2 = 113198 by norm_num]
      have h2 : (2 : ZMod 226397)^113198 = ((226396 : ℕ) : ZMod 226397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (226397-1)/56599 = 4 by norm_num]
      have h2 : (2 : ZMod 226397)^4 = ((16 : ℕ) : ZMod 226397) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4134621850283 : Nat.Prime 4134621850283 := by
  refine lucas_primality 4134621850283 (2 : ZMod 4134621850283) ?_ (fun r hr hd => ?_)
  · rw [show 4134621850283-1 = 4134621850282 by norm_num]
    reduce_mod_char
  · have e : 4134621850283-1 = [2^1,7^1,11^1,118589^1,226397^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4134621850283-1)/2 = 2067310925141 by norm_num]
      have h2 : (2 : ZMod 4134621850283)^2067310925141 = ((4134621850282 : ℕ) : ZMod 4134621850283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4134621850283-1)/7 = 590660264326 by norm_num]
      have h2 : (2 : ZMod 4134621850283)^590660264326 = ((3844959631469 : ℕ) : ZMod 4134621850283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4134621850283-1)/11 = 375874713662 by norm_num]
      have h2 : (2 : ZMod 4134621850283)^375874713662 = ((1865994453993 : ℕ) : ZMod 4134621850283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_118589).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4134621850283-1)/118589 = 34865138 by norm_num]
      have h2 : (2 : ZMod 4134621850283)^34865138 = ((213907791595 : ℕ) : ZMod 4134621850283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_226397).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4134621850283-1)/226397 = 18262706 by norm_num]
      have h2 : (2 : ZMod 4134621850283)^18262706 = ((1499939784539 : ℕ) : ZMod 4134621850283) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_5811461921 : Nat.Prime 5811461921 := by
  refine lucas_primality 5811461921 (3 : ZMod 5811461921) ?_ (fun r hr hd => ?_)
  · rw [show 5811461921-1 = 5811461920 by norm_num]
    reduce_mod_char
  · have e : 5811461921-1 = [2^5,5^1,11^1,919^1,3593^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5811461921-1)/2 = 2905730960 by norm_num]
      have h2 : (3 : ZMod 5811461921)^2905730960 = ((5811461920 : ℕ) : ZMod 5811461921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5811461921-1)/5 = 1162292384 by norm_num]
      have h2 : (3 : ZMod 5811461921)^1162292384 = ((3586335869 : ℕ) : ZMod 5811461921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5811461921-1)/11 = 528314720 by norm_num]
      have h2 : (3 : ZMod 5811461921)^528314720 = ((3397753360 : ℕ) : ZMod 5811461921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5811461921-1)/919 = 6323680 by norm_num]
      have h2 : (3 : ZMod 5811461921)^6323680 = ((370814047 : ℕ) : ZMod 5811461921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (5811461921-1)/3593 = 1617440 by norm_num]
      have h2 : (3 : ZMod 5811461921)^1617440 = ((5170554289 : ℕ) : ZMod 5811461921) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11622923843 : Nat.Prime 11622923843 := by
  refine lucas_primality 11622923843 (2 : ZMod 11622923843) ?_ (fun r hr hd => ?_)
  · rw [show 11622923843-1 = 11622923842 by norm_num]
    reduce_mod_char
  · have e : 11622923843-1 = [2^1,5811461921^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11622923843-1)/2 = 5811461921 by norm_num]
      have h2 : (2 : ZMod 11622923843)^5811461921 = ((11622923842 : ℕ) : ZMod 11622923843) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_5811461921).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11622923843-1)/5811461921 = 2 by norm_num]
      have h2 : (2 : ZMod 11622923843)^2 = ((4 : ℕ) : ZMod 11622923843) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4184252583481 : Nat.Prime 4184252583481 := by
  refine lucas_primality 4184252583481 (7 : ZMod 4184252583481) ?_ (fun r hr hd => ?_)
  · rw [show 4184252583481-1 = 4184252583480 by norm_num]
    reduce_mod_char
  · have e : 4184252583481-1 = [2^3,3^2,5^1,11622923843^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4184252583481-1)/2 = 2092126291740 by norm_num]
      have h2 : (7 : ZMod 4184252583481)^2092126291740 = ((4184252583480 : ℕ) : ZMod 4184252583481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4184252583481-1)/3 = 1394750861160 by norm_num]
      have h2 : (7 : ZMod 4184252583481)^1394750861160 = ((1836206324704 : ℕ) : ZMod 4184252583481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4184252583481-1)/5 = 836850516696 by norm_num]
      have h2 : (7 : ZMod 4184252583481)^836850516696 = ((1052001631289 : ℕ) : ZMod 4184252583481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_11622923843).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4184252583481-1)/11622923843 = 360 by norm_num]
      have h2 : (7 : ZMod 4184252583481)^360 = ((306529137784 : ℕ) : ZMod 4184252583481) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_112795393 : Nat.Prime 112795393 := by
  refine lucas_primality 112795393 (5 : ZMod 112795393) ?_ (fun r hr hd => ?_)
  · rw [show 112795393-1 = 112795392 by norm_num]
    reduce_mod_char
  · have e : 112795393-1 = [2^8,3^1,227^1,647^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (112795393-1)/2 = 56397696 by norm_num]
      have h2 : (5 : ZMod 112795393)^56397696 = ((112795392 : ℕ) : ZMod 112795393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (112795393-1)/3 = 37598464 by norm_num]
      have h2 : (5 : ZMod 112795393)^37598464 = ((97743601 : ℕ) : ZMod 112795393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (112795393-1)/227 = 496896 by norm_num]
      have h2 : (5 : ZMod 112795393)^496896 = ((54381807 : ℕ) : ZMod 112795393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (112795393-1)/647 = 174336 by norm_num]
      have h2 : (5 : ZMod 112795393)^174336 = ((99687240 : ℕ) : ZMod 112795393) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_676772359 : Nat.Prime 676772359 := by
  refine lucas_primality 676772359 (3 : ZMod 676772359) ?_ (fun r hr hd => ?_)
  · rw [show 676772359-1 = 676772358 by norm_num]
    reduce_mod_char
  · have e : 676772359-1 = [2^1,3^1,112795393^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (676772359-1)/2 = 338386179 by norm_num]
      have h2 : (3 : ZMod 676772359)^338386179 = ((676772358 : ℕ) : ZMod 676772359) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (676772359-1)/3 = 225590786 by norm_num]
      have h2 : (3 : ZMod 676772359)^225590786 = ((28062498 : ℕ) : ZMod 676772359) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_112795393).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (676772359-1)/112795393 = 6 by norm_num]
      have h2 : (3 : ZMod 676772359)^6 = ((729 : ℕ) : ZMod 676772359) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_1132916928967 : Nat.Prime 1132916928967 := by
  refine lucas_primality 1132916928967 (3 : ZMod 1132916928967) ?_ (fun r hr hd => ?_)
  · rw [show 1132916928967-1 = 1132916928966 by norm_num]
    reduce_mod_char
  · have e : 1132916928967-1 = [2^1,3^3,31^1,676772359^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1132916928967-1)/2 = 566458464483 by norm_num]
      have h2 : (3 : ZMod 1132916928967)^566458464483 = ((1132916928966 : ℕ) : ZMod 1132916928967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1132916928967-1)/3 = 377638976322 by norm_num]
      have h2 : (3 : ZMod 1132916928967)^377638976322 = ((1009354214345 : ℕ) : ZMod 1132916928967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1132916928967-1)/31 = 36545707386 by norm_num]
      have h2 : (3 : ZMod 1132916928967)^36545707386 = ((666895414054 : ℕ) : ZMod 1132916928967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_676772359).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (1132916928967-1)/676772359 = 1674 by norm_num]
      have h2 : (3 : ZMod 1132916928967)^1674 = ((1070808307564 : ℕ) : ZMod 1132916928967) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_6797501573803 : Nat.Prime 6797501573803 := by
  refine lucas_primality 6797501573803 (2 : ZMod 6797501573803) ?_ (fun r hr hd => ?_)
  · rw [show 6797501573803-1 = 6797501573802 by norm_num]
    reduce_mod_char
  · have e : 6797501573803-1 = [2^1,3^1,1132916928967^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6797501573803-1)/2 = 3398750786901 by norm_num]
      have h2 : (2 : ZMod 6797501573803)^3398750786901 = ((6797501573802 : ℕ) : ZMod 6797501573803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6797501573803-1)/3 = 2265833857934 by norm_num]
      have h2 : (2 : ZMod 6797501573803)^2265833857934 = ((5306719652888 : ℕ) : ZMod 6797501573803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_1132916928967).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (6797501573803-1)/1132916928967 = 6 by norm_num]
      have h2 : (2 : ZMod 6797501573803)^6 = ((64 : ℕ) : ZMod 6797501573803) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_528947 : Nat.Prime 528947 := by
  refine lucas_primality 528947 (2 : ZMod 528947) ?_ (fun r hr hd => ?_)
  · rw [show 528947-1 = 528946 by norm_num]
    reduce_mod_char
  · have e : 528947-1 = [2^1,11^1,24043^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (528947-1)/2 = 264473 by norm_num]
      have h2 : (2 : ZMod 528947)^264473 = ((528946 : ℕ) : ZMod 528947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (528947-1)/11 = 48086 by norm_num]
      have h2 : (2 : ZMod 528947)^48086 = ((147080 : ℕ) : ZMod 528947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (528947-1)/24043 = 22 by norm_num]
      have h2 : (2 : ZMod 528947)^22 = ((491675 : ℕ) : ZMod 528947) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_9030884567723 : Nat.Prime 9030884567723 := by
  refine lucas_primality 9030884567723 (2 : ZMod 9030884567723) ?_ (fun r hr hd => ?_)
  · rw [show 9030884567723-1 = 9030884567722 by norm_num]
    reduce_mod_char
  · have e : 9030884567723-1 = [2^1,223^1,38281^1,528947^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9030884567723-1)/2 = 4515442283861 by norm_num]
      have h2 : (2 : ZMod 9030884567723)^4515442283861 = ((9030884567722 : ℕ) : ZMod 9030884567723) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9030884567723-1)/223 = 40497240214 by norm_num]
      have h2 : (2 : ZMod 9030884567723)^40497240214 = ((7656677129094 : ℕ) : ZMod 9030884567723) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9030884567723-1)/38281 = 235910362 by norm_num]
      have h2 : (2 : ZMod 9030884567723)^235910362 = ((7965144686074 : ℕ) : ZMod 9030884567723) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_528947).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (9030884567723-1)/528947 = 17073326 by norm_num]
      have h2 : (2 : ZMod 9030884567723)^17073326 = ((1052282925244 : ℕ) : ZMod 9030884567723) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_4444091 : Nat.Prime 4444091 := by
  refine lucas_primality 4444091 (6 : ZMod 4444091) ?_ (fun r hr hd => ?_)
  · rw [show 4444091-1 = 4444090 by norm_num]
    reduce_mod_char
  · have e : 4444091-1 = [2^1,5^1,7^1,63487^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4444091-1)/2 = 2222045 by norm_num]
      have h2 : (6 : ZMod 4444091)^2222045 = ((4444090 : ℕ) : ZMod 4444091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4444091-1)/5 = 888818 by norm_num]
      have h2 : (6 : ZMod 4444091)^888818 = ((801688 : ℕ) : ZMod 4444091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4444091-1)/7 = 634870 by norm_num]
      have h2 : (6 : ZMod 4444091)^634870 = ((1085905 : ℕ) : ZMod 4444091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (4444091-1)/63487 = 70 by norm_num]
      have h2 : (6 : ZMod 4444091)^70 = ((1948396 : ℕ) : ZMod 4444091) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_33144030679 : Nat.Prime 33144030679 := by
  refine lucas_primality 33144030679 (3 : ZMod 33144030679) ?_ (fun r hr hd => ?_)
  · rw [show 33144030679-1 = 33144030678 by norm_num]
    reduce_mod_char
  · have e : 33144030679-1 = [2^1,3^1,11^1,113^1,4444091^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (33144030679-1)/2 = 16572015339 by norm_num]
      have h2 : (3 : ZMod 33144030679)^16572015339 = ((33144030678 : ℕ) : ZMod 33144030679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (33144030679-1)/3 = 11048010226 by norm_num]
      have h2 : (3 : ZMod 33144030679)^11048010226 = ((17763790228 : ℕ) : ZMod 33144030679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (33144030679-1)/11 = 3013093698 by norm_num]
      have h2 : (3 : ZMod 33144030679)^3013093698 = ((27584936246 : ℕ) : ZMod 33144030679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (33144030679-1)/113 = 293310006 by norm_num]
      have h2 : (3 : ZMod 33144030679)^293310006 = ((12236353475 : ℕ) : ZMod 33144030679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_4444091).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (33144030679-1)/4444091 = 7458 by norm_num]
      have h2 : (3 : ZMod 33144030679)^7458 = ((9074301158 : ℕ) : ZMod 33144030679) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_11865562983083 : Nat.Prime 11865562983083 := by
  refine lucas_primality 11865562983083 (2 : ZMod 11865562983083) ?_ (fun r hr hd => ?_)
  · rw [show 11865562983083-1 = 11865562983082 by norm_num]
    reduce_mod_char
  · have e : 11865562983083-1 = [2^1,179^1,33144030679^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x,hx,hrx⟩ := (Prime.dvd_prod_iff hr.prime).mp hd
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11865562983083-1)/2 = 5932781491541 by norm_num]
      have h2 : (2 : ZMod 11865562983083)^5932781491541 = ((11865562983082 : ℕ) : ZMod 11865562983083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11865562983083-1)/179 = 66288061358 by norm_num]
      have h2 : (2 : ZMod 11865562983083)^66288061358 = ((10405891515305 : ℕ) : ZMod 11865562983083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hr prime_33144030679).mp (hr.dvd_of_dvd_pow hrx)
      subst h1
      rw [show (11865562983083-1)/33144030679 = 358 by norm_num]
      have h2 : (2 : ZMod 11865562983083)^358 = ((3010883791997 : ℕ) : ZMod 11865562983083) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem no_seed_2027224563713 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 2027224563713) (hd : 2027224563713 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h2027224563713 := seed 2027224563713 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 2027224563713 h2027224563713 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_2748779069441 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 2748779069441) (hd : 2748779069441 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h2748779069441 := seed 2748779069441 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 2748779069441 h2748779069441 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_4294967296001 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 4294967296001) (hd : 4294967296001 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h4294967296001 := seed 4294967296001 hq (by decide) (by decide) hd
  have h16243343 := child 16243343 prime_16243343 (by decide) (by decide) 4294967296001 h4294967296001 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 16243343 h16243343 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_5119601016833 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 5119601016833) (hd : 5119601016833 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h5119601016833 := seed 5119601016833 hq (by decide) (by decide) hd
  have h12366186031 := child 12366186031 prime_12366186031 (by decide) (by decide) 5119601016833 h5119601016833 (by decide)
  have h29 := child 29 (by norm_num) (by decide) (by decide) 12366186031 h12366186031 (by decide)
  have h109 := child 109 (by norm_num) (by decide) (by decide) 12366186031 h12366186031 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 109 h109 29 h29 (by decide) (by decide)
  norm_num at bad

theorem no_seed_5841155522561 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 5841155522561) (hd : 5841155522561 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h5841155522561 := seed 5841155522561 hq (by decide) (by decide) hd
  have h2609 := child 2609 (by norm_num) (by decide) (by decide) 5841155522561 h5841155522561 (by decide)
  have h29 := child 29 (by norm_num) (by decide) (by decide) 2609 h2609 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 29 h29 2609 h2609 (by decide) (by decide)
  norm_num at bad

theorem no_seed_6150393167873 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 6150393167873) (hd : 6150393167873 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h6150393167873 := seed 6150393167873 hq (by decide) (by decide) hd
  have h91859981 := child 91859981 prime_91859981 (by decide) (by decide) 6150393167873 h6150393167873 (by decide)
  have h15309997 := child 15309997 prime_15309997 (by decide) (by decide) 91859981 h91859981 (by decide)
  have h9533 := child 9533 (by norm_num) (by decide) (by decide) 15309997 h15309997 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 9533 h9533 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_6768868458497 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 6768868458497) (hd : 6768868458497 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h6768868458497 := seed 6768868458497 hq (by decide) (by decide) hd
  have h1128144743083 := child 1128144743083 prime_1128144743083 (by decide) (by decide) 6768868458497 h6768868458497 (by decide)
  have h282036185771 := child 282036185771 prime_282036185771 (by decide) (by decide) 1128144743083 h1128144743083 (by decide)
  have h2136637771 := child 2136637771 prime_2136637771 (by decide) (by decide) 282036185771 h282036185771 (by decide)
  exact coreFree 67 (by norm_num) (by decide) (by decide) (by decide) 2136637771 h2136637771 (by decide)

theorem no_seed_7799660609537 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 7799660609537) (hd : 7799660609537 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h7799660609537 := seed 7799660609537 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 7799660609537 h7799660609537 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_8624294330369 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 8624294330369) (hd : 8624294330369 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h8624294330369 := seed 8624294330369 hq (by decide) (by decide) hd
  have h36514223 := child 36514223 prime_36514223 (by decide) (by decide) 8624294330369 h8624294330369 (by decide)
  have h5897 := child 5897 (by norm_num) (by decide) (by decide) 36514223 h36514223 (by decide)
  have h983 := child 983 (by norm_num) (by decide) (by decide) 5897 h5897 (by decide)
  have h41 := child 41 (by norm_num) (by decide) (by decide) 983 h983 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 41 h41 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_10479720202241 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 10479720202241) (hd : 10479720202241 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h10479720202241 := seed 10479720202241 hq (by decide) (by decide) hd
  have h41 := child 41 (by norm_num) (by decide) (by decide) 10479720202241 h10479720202241 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 41 h41 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_10685878632449 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 10685878632449) (hd : 10685878632449 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h10685878632449 := seed 10685878632449 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 10685878632449 h10685878632449 (by decide)

theorem no_seed_12025908428801 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 12025908428801) (hd : 12025908428801 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h12025908428801 := seed 12025908428801 hq (by decide) (by decide) hd
  have h2671 := child 2671 (by norm_num) (by decide) (by decide) 12025908428801 h12025908428801 (by decide)
  have h167 := child 167 (by norm_num) (by decide) (by decide) 2671 h2671 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 167 h167 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_12232066859009 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 12232066859009) (hd : 12232066859009 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h12232066859009 := seed 12232066859009 hq (by decide) (by decide) hd
  have h103 := child 103 (by norm_num) (by decide) (by decide) 12232066859009 h12232066859009 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 103 h103 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_16561393893377 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 16561393893377) (hd : 16561393893377 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h16561393893377 := seed 16561393893377 hq (by decide) (by decide) hd
  have h113 := child 113 (by norm_num) (by decide) (by decide) 16561393893377 h16561393893377 (by decide)
  have h2714092739 := child 2714092739 prime_2714092739 (by decide) (by decide) 16561393893377 h16561393893377 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 113 h113 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 2714092739 h2714092739 (by decide) (by decide)
  norm_num at bad

theorem no_seed_17076789968897 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 17076789968897) (hd : 17076789968897 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h17076789968897 := seed 17076789968897 hq (by decide) (by decide) hd
  have bad := unique 17 (by norm_num) (by decide) (by decide) 17076789968897 h17076789968897 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_18519898980353 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 18519898980353) (hd : 18519898980353 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h18519898980353 := seed 18519898980353 hq (by decide) (by decide) hd
  have h3086649830059 := child 3086649830059 prime_3086649830059 (by decide) (by decide) 18519898980353 h18519898980353 (by decide)
  have h4171148419 := child 4171148419 prime_4171148419 (by decide) (by decide) 3086649830059 h3086649830059 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 4171148419 h4171148419 3086649830059 h3086649830059 (by decide) (by decide)
  norm_num at bad

theorem no_seed_18726057410561 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 18726057410561) (hd : 18726057410561 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h18726057410561 := seed 18726057410561 hq (by decide) (by decide) hd
  have h1459 := child 1459 (by norm_num) (by decide) (by decide) 18726057410561 h18726057410561 (by decide)
  have h713047651 := child 713047651 prime_713047651 (by decide) (by decide) 18726057410561 h18726057410561 (by decide)
  have h73 := child 73 (by norm_num) (by decide) (by decide) 1459 h1459 (by decide)
  have h178261913 := child 178261913 prime_178261913 (by decide) (by decide) 713047651 h713047651 (by decide)
  have h37 := child 37 (by norm_num) (by decide) (by decide) 73 h73 (by decide)
  have bad := unique 19 (by norm_num) (by decide) (by decide) 37 h37 178261913 h178261913 (by decide) (by decide)
  norm_num at bad

theorem no_seed_19035295055873 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 19035295055873) (hd : 19035295055873 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h19035295055873 := seed 19035295055873 hq (by decide) (by decide) hd
  have h1057516391993 := child 1057516391993 prime_1057516391993 (by decide) (by decide) 19035295055873 h19035295055873 (by decide)
  have h176252731999 := child 176252731999 prime_176252731999 (by decide) (by decide) 1057516391993 h1057516391993 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 176252731999 h176252731999 (by decide)

theorem no_seed_19756849561601 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 19756849561601) (hd : 19756849561601 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h19756849561601 := seed 19756849561601 hq (by decide) (by decide) hd
  have h29 := child 29 (by norm_num) (by decide) (by decide) 19756849561601 h19756849561601 (by decide)
  have h179 := child 179 (by norm_num) (by decide) (by decide) 19756849561601 h19756849561601 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 179 h179 29 h29 (by decide) (by decide)
  norm_num at bad

theorem no_seed_20581483282433 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 20581483282433) (hd : 20581483282433 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h20581483282433 := seed 20581483282433 hq (by decide) (by decide) hd
  have bad := unique 17 (by norm_num) (by decide) (by decide) 20581483282433 h20581483282433 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_22643067584513 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 22643067584513) (hd : 22643067584513 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h22643067584513 := seed 22643067584513 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 22643067584513 h22643067584513 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_22746146799617 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 22746146799617) (hd : 22746146799617 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h22746146799617 := seed 22746146799617 hq (by decide) (by decide) hd
  have h167 := child 167 (by norm_num) (by decide) (by decide) 22746146799617 h22746146799617 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 167 h167 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_23364622090241 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 23364622090241) (hd : 23364622090241 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h23364622090241 := seed 23364622090241 hq (by decide) (by decide) hd
  have h46747 := child 46747 (by norm_num) (by decide) (by decide) 23364622090241 h23364622090241 (by decide)
  have bad := unique 31 (by norm_num) (by decide) (by decide) 46747 h46747 23364622090241 h23364622090241 (by decide) (by decide)
  norm_num at bad

theorem no_seed_24807731101697 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 24807731101697) (hd : 24807731101697 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h24807731101697 := seed 24807731101697 hq (by decide) (by decide) hd
  have h4134621850283 := child 4134621850283 prime_4134621850283 (by decide) (by decide) 24807731101697 h24807731101697 (by decide)
  have h449 := child 449 (by norm_num) (by decide) (by decide) 4134621850283 h4134621850283 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 449 h449 (by decide)

theorem no_seed_25632364822529 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 25632364822529) (hd : 25632364822529 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h25632364822529 := seed 25632364822529 hq (by decide) (by decide) hd
  have h2897 := child 2897 (by norm_num) (by decide) (by decide) 25632364822529 h25632364822529 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 2897 h2897 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_26456998543361 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 26456998543361) (hd : 26456998543361 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h26456998543361 := seed 26456998543361 hq (by decide) (by decide) hd
  have h6915463 := child 6915463 prime_6915463 (by decide) (by decide) 26456998543361 h26456998543361 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 6915463 h6915463 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_27281632264193 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 27281632264193) (hd : 27281632264193 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h27281632264193 := seed 27281632264193 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 27281632264193 h27281632264193 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_27384711479297 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 27384711479297) (hd : 27384711479297 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h27384711479297 := seed 27384711479297 hq (by decide) (by decide) hd
  have h41 := child 41 (by norm_num) (by decide) (by decide) 27384711479297 h27384711479297 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 41 h41 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_27797028339713 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 27797028339713) (hd : 27797028339713 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h27797028339713 := seed 27797028339713 hq (by decide) (by decide) hd
  have h2179 := child 2179 (by norm_num) (by decide) (by decide) 27797028339713 h27797028339713 (by decide)
  have h109 := child 109 (by norm_num) (by decide) (by decide) 2179 h2179 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 109 h109 2179 h2179 (by decide) (by decide)
  norm_num at bad

theorem no_seed_28930899705857 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 28930899705857) (hd : 28930899705857 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h28930899705857 := seed 28930899705857 hq (by decide) (by decide) hd
  have h509 := child 509 (by norm_num) (by decide) (by decide) 28930899705857 h28930899705857 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 509 h509 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_32332513804289 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 32332513804289) (hd : 32332513804289 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h32332513804289 := seed 32332513804289 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 32332513804289 h32332513804289 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_33466385170433 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 33466385170433) (hd : 33466385170433 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h33466385170433 := seed 33466385170433 hq (by decide) (by decide) hd
  have h569603 := child 569603 prime_569603 (by decide) (by decide) 33466385170433 h33466385170433 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 569603 h569603 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_34187939676161 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 34187939676161) (hd : 34187939676161 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h34187939676161 := seed 34187939676161 hq (by decide) (by decide) hd
  have h1021 := child 1021 (by norm_num) (by decide) (by decide) 34187939676161 h34187939676161 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 1021 h1021 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_34703335751681 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 34703335751681) (hd : 34703335751681 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h34703335751681 := seed 34703335751681 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 34703335751681 h34703335751681 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_35012573396993 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 35012573396993) (hd : 35012573396993 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h35012573396993 := seed 35012573396993 hq (by decide) (by decide) hd
  have h60214309 := child 60214309 prime_60214309 (by decide) (by decide) 35012573396993 h35012573396993 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 60214309 h60214309 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_35424890257409 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 35424890257409) (hd : 35424890257409 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h35424890257409 := seed 35424890257409 hq (by decide) (by decide) hd
  have h393609891749 := child 393609891749 prime_393609891749 (by decide) (by decide) 35424890257409 h35424890257409 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 393609891749 h393609891749 (by decide)

theorem no_seed_36455682408449 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 36455682408449) (hd : 36455682408449 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h36455682408449 := seed 36455682408449 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 36455682408449 h36455682408449 (by decide)

theorem no_seed_36661840838657 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 36661840838657) (hd : 36661840838657 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h36661840838657 := seed 36661840838657 hq (by decide) (by decide) hd
  exact squarefree 7 (by norm_num) (by decide) (by decide) 36661840838657 h36661840838657 (by decide)

theorem no_seed_37177236914177 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 37177236914177) (hd : 37177236914177 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h37177236914177 := seed 37177236914177 hq (by decide) (by decide) hd
  have h9402437257 := child 9402437257 prime_9402437257 (by decide) (by decide) 37177236914177 h37177236914177 (by decide)
  have h41 := child 41 (by norm_num) (by decide) (by decide) 9402437257 h9402437257 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 41 h41 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_37486474559489 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 37486474559489) (hd : 37486474559489 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h37486474559489 := seed 37486474559489 hq (by decide) (by decide) hd
  have h499 := child 499 (by norm_num) (by decide) (by decide) 37486474559489 h37486474559489 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 499 h499 (by decide)

theorem no_seed_37589553774593 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 37589553774593) (hd : 37589553774593 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h37589553774593 := seed 37589553774593 hq (by decide) (by decide) hd
  have h373 := child 373 (by norm_num) (by decide) (by decide) 37589553774593 h37589553774593 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 373 h373 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_38723425140737 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 38723425140737) (hd : 38723425140737 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h38723425140737 := seed 38723425140737 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 38723425140737 h38723425140737 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_40785009442817 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 40785009442817) (hd : 40785009442817 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h40785009442817 := seed 40785009442817 hq (by decide) (by decide) hd
  have h6797501573803 := child 6797501573803 prime_6797501573803 (by decide) (by decide) 40785009442817 h40785009442817 (by decide)
  have h1699375393451 := child 1699375393451 prime_1699375393451 (by decide) (by decide) 6797501573803 h6797501573803 (by decide)
  have h40009 := child 40009 (by norm_num) (by decide) (by decide) 1699375393451 h1699375393451 (by decide)
  have h321779 := child 321779 prime_321779 (by decide) (by decide) 1699375393451 h1699375393451 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 321779 h321779 40009 h40009 (by decide) (by decide)
  norm_num at bad

theorem no_seed_41197326303233 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 41197326303233) (hd : 41197326303233 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h41197326303233 := seed 41197326303233 hq (by decide) (by decide) hd
  have h101 := child 101 (by norm_num) (by decide) (by decide) 41197326303233 h41197326303233 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 101 h101 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_42846593744897 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 42846593744897) (hd : 42846593744897 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h42846593744897 := seed 42846593744897 hq (by decide) (by decide) hd
  have h3516050693 := child 3516050693 prime_3516050693 (by decide) (by decide) 42846593744897 h42846593744897 (by decide)
  have h13 := child 13 (by norm_num) (by decide) (by decide) 3516050693 h3516050693 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_42949672960001 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 42949672960001) (hd : 42949672960001 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h42949672960001 := seed 42949672960001 hq (by decide) (by decide) hd
  have h271771 := child 271771 prime_271771 (by decide) (by decide) 42949672960001 h42949672960001 (by decide)
  have h67943 := child 67943 (by norm_num) (by decide) (by decide) 271771 h271771 (by decide)
  have bad := unique 19 (by norm_num) (by decide) (by decide) 67943 h67943 42949672960001 h42949672960001 (by decide) (by decide)
  norm_num at bad

theorem no_seed_45732811767809 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 45732811767809) (hd : 45732811767809 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h45732811767809 := seed 45732811767809 hq (by decide) (by decide) hd
  have h49175066417 := child 49175066417 prime_49175066417 (by decide) (by decide) 45732811767809 h45732811767809 (by decide)
  have h59 := child 59 (by norm_num) (by decide) (by decide) 49175066417 h49175066417 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 59 h59 45732811767809 h45732811767809 (by decide) (by decide)
  norm_num at bad

theorem no_seed_50474455662593 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 50474455662593) (hd : 50474455662593 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h50474455662593 := seed 50474455662593 hq (by decide) (by decide) hd
  have h103837 := child 103837 prime_103837 (by decide) (by decide) 50474455662593 h50474455662593 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 103837 h103837 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_50577534877697 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 50577534877697) (hd : 50577534877697 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h50577534877697 := seed 50577534877697 hq (by decide) (by decide) hd
  have h36721 := child 36721 (by norm_num) (by decide) (by decide) 50577534877697 h50577534877697 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 36721 h36721 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_51608327028737 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 51608327028737) (hd : 51608327028737 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h51608327028737 := seed 51608327028737 hq (by decide) (by decide) hd
  have h101 := child 101 (by norm_num) (by decide) (by decide) 51608327028737 h51608327028737 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 101 h101 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_54185307406337 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 54185307406337) (hd : 54185307406337 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h54185307406337 := seed 54185307406337 hq (by decide) (by decide) hd
  have h9030884567723 := child 9030884567723 prime_9030884567723 (by decide) (by decide) 54185307406337 h54185307406337 (by decide)
  have h1799929 := child 1799929 prime_1799929 (by decide) (by decide) 9030884567723 h9030884567723 (by decide)
  have h46457 := child 46457 (by norm_num) (by decide) (by decide) 9030884567723 h9030884567723 (by decide)
  have h29 := child 29 (by norm_num) (by decide) (by decide) 46457 h46457 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 29 h29 1799929 h1799929 (by decide) (by decide)
  norm_num at bad

theorem no_seed_54803782696961 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 54803782696961) (hd : 54803782696961 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h54803782696961 := seed 54803782696961 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 54803782696961 h54803782696961 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_55525337202689 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 55525337202689) (hd : 55525337202689 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h55525337202689 := seed 55525337202689 hq (by decide) (by decide) hd
  have h157 := child 157 (by norm_num) (by decide) (by decide) 55525337202689 h55525337202689 (by decide)
  have h79 := child 79 (by norm_num) (by decide) (by decide) 157 h157 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 79 h79 55525337202689 h55525337202689 (by decide) (by decide)
  norm_num at bad

theorem no_seed_56040733278209 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 56040733278209) (hd : 56040733278209 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h56040733278209 := seed 56040733278209 hq (by decide) (by decide) hd
  have h109 := child 109 (by norm_num) (by decide) (by decide) 56040733278209 h56040733278209 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 109 h109 56040733278209 h56040733278209 (by decide) (by decide)
  norm_num at bad

theorem no_seed_56556129353729 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 56556129353729) (hd : 56556129353729 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h56556129353729 := seed 56556129353729 hq (by decide) (by decide) hd
  have h89 := child 89 (by norm_num) (by decide) (by decide) 56556129353729 h56556129353729 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 89 h89 56556129353729 h56556129353729 (by decide) (by decide)
  norm_num at bad

theorem no_seed_56865366999041 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 56865366999041) (hd : 56865366999041 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h56865366999041 := seed 56865366999041 hq (by decide) (by decide) hd
  exact squarefree 7 (by norm_num) (by decide) (by decide) 56865366999041 h56865366999041 (by decide)

theorem no_seed_58926951301121 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 58926951301121) (hd : 58926951301121 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h58926951301121 := seed 58926951301121 hq (by decide) (by decide) hd
  have h302833 := child 302833 prime_302833 (by decide) (by decide) 58926951301121 h58926951301121 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 302833 h302833 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_60163901882369 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 60163901882369) (hd : 60163901882369 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h60163901882369 := seed 60163901882369 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 60163901882369 h60163901882369 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_60266981097473 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 60266981097473) (hd : 60266981097473 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h60266981097473 := seed 60266981097473 hq (by decide) (by decide) hd
  have h11353 := child 11353 (by norm_num) (by decide) (by decide) 60266981097473 h60266981097473 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 11353 h11353 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_62328565399553 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 62328565399553) (hd : 62328565399553 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h62328565399553 := seed 62328565399553 hq (by decide) (by decide) hd
  have h51916849 := child 51916849 prime_51916849 (by decide) (by decide) 62328565399553 h62328565399553 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 51916849 h51916849 (by decide)

theorem no_seed_62534723829761 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 62534723829761) (hd : 62534723829761 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h62534723829761 := seed 62534723829761 hq (by decide) (by decide) hd
  have h548550209033 := child 548550209033 prime_548550209033 (by decide) (by decide) 62534723829761 h62534723829761 (by decide)
  have h1321 := child 1321 (by norm_num) (by decide) (by decide) 548550209033 h548550209033 (by decide)
  exact coreFree 661 (by norm_num) (by decide) (by decide) (by decide) 1321 h1321 (by decide)

theorem no_seed_64493228916737 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 64493228916737) (hd : 64493228916737 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h64493228916737 := seed 64493228916737 hq (by decide) (by decide) hd
  have h19 := child 19 (by norm_num) (by decide) (by decide) 64493228916737 h64493228916737 (by decide)
  have h188576692739 := child 188576692739 prime_188576692739 (by decide) (by decide) 64493228916737 h64493228916737 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 188576692739 h188576692739 19 h19 (by decide) (by decide)
  norm_num at bad

theorem no_seed_65008624992257 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 65008624992257) (hd : 65008624992257 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h65008624992257 := seed 65008624992257 hq (by decide) (by decide) hd
  have h31079 := child 31079 (by norm_num) (by decide) (by decide) 65008624992257 h65008624992257 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 31079 h31079 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_65936337928193 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 65936337928193) (hd : 65936337928193 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h65936337928193 := seed 65936337928193 hq (by decide) (by decide) hd
  have h275357 := child 275357 prime_275357 (by decide) (by decide) 65936337928193 h65936337928193 (by decide)
  have h45893 := child 45893 (by norm_num) (by decide) (by decide) 275357 h275357 (by decide)
  have h7649 := child 7649 (by norm_num) (by decide) (by decide) 45893 h45893 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 7649 h7649 (by decide)

theorem no_seed_69234872811521 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 69234872811521) (hd : 69234872811521 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h69234872811521 := seed 69234872811521 hq (by decide) (by decide) hd
  have h3359 := child 3359 (by norm_num) (by decide) (by decide) 69234872811521 h69234872811521 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 3359 h3359 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_71193377898497 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 71193377898497) (hd : 71193377898497 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h71193377898497 := seed 71193377898497 hq (by decide) (by decide) hd
  have h11865562983083 := child 11865562983083 prime_11865562983083 (by decide) (by decide) 71193377898497 h71193377898497 (by decide)
  have h5581 := child 5581 (by norm_num) (by decide) (by decide) 11865562983083 h11865562983083 (by decide)
  have h2791 := child 2791 (by norm_num) (by decide) (by decide) 5581 h5581 (by decide)
  have h349 := child 349 (by norm_num) (by decide) (by decide) 2791 h2791 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 349 h349 (by decide)

theorem no_seed_71296457113601 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 71296457113601) (hd : 71296457113601 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h71296457113601 := seed 71296457113601 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 71296457113601 h71296457113601 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_71502615543809 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 71502615543809) (hd : 71502615543809 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h71502615543809 := seed 71502615543809 hq (by decide) (by decide) hd
  have h483829 := child 483829 prime_483829 (by decide) (by decide) 71502615543809 h71502615543809 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 483829 h483829 71502615543809 h71502615543809 (by decide) (by decide)
  norm_num at bad

theorem no_seed_72533407694849 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 72533407694849) (hd : 72533407694849 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h72533407694849 := seed 72533407694849 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 72533407694849 h72533407694849 (by decide)

theorem no_seed_72636486909953 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 72636486909953) (hd : 72636486909953 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h72636486909953 := seed 72636486909953 hq (by decide) (by decide) hd
  exact squarefree 53 (by norm_num) (by decide) (by decide) 72636486909953 h72636486909953 (by decide)

theorem no_seed_74182675136513 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 74182675136513) (hd : 74182675136513 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h74182675136513 := seed 74182675136513 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 74182675136513 h74182675136513 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_74698071212033 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 74698071212033) (hd : 74698071212033 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h74698071212033 := seed 74698071212033 hq (by decide) (by decide) hd
  have h1063 := child 1063 (by norm_num) (by decide) (by decide) 74698071212033 h74698071212033 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 1063 h1063 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_75316546502657 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 75316546502657) (hd : 75316546502657 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h75316546502657 := seed 75316546502657 hq (by decide) (by decide) hd
  have h4184252583481 := child 4184252583481 prime_4184252583481 (by decide) (by decide) 75316546502657 h75316546502657 (by decide)
  have h13546619 := child 13546619 prime_13546619 (by decide) (by decide) 4184252583481 h4184252583481 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 13546619 h13546619 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_75831942578177 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 75831942578177) (hd : 75831942578177 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h75831942578177 := seed 75831942578177 hq (by decide) (by decide) hd
  have h59 := child 59 (by norm_num) (by decide) (by decide) 75831942578177 h75831942578177 (by decide)
  have h347 := child 347 (by norm_num) (by decide) (by decide) 75831942578177 h75831942578177 (by decide)
  have h29 := child 29 (by norm_num) (by decide) (by decide) 347 h347 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 29 h29 59 h59 (by decide) (by decide)
  norm_num at bad

theorem no_seed_77996606095361 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 77996606095361) (hd : 77996606095361 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h77996606095361 := seed 77996606095361 hq (by decide) (by decide) hd
  have h31880659 := child 31880659 prime_31880659 (by decide) (by decide) 77996606095361 h77996606095361 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 31880659 h31880659 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_78718160601089 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 78718160601089) (hd : 78718160601089 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h78718160601089 := seed 78718160601089 hq (by decide) (by decide) hd
  have h719 := child 719 (by norm_num) (by decide) (by decide) 78718160601089 h78718160601089 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 719 h719 78718160601089 h78718160601089 (by decide) (by decide)
  norm_num at bad

theorem no_seed_79748952752129 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 79748952752129) (hd : 79748952752129 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h79748952752129 := seed 79748952752129 hq (by decide) (by decide) hd
  have h266369 := child 266369 prime_266369 (by decide) (by decide) 79748952752129 h79748952752129 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 266369 h266369 79748952752129 h79748952752129 (by decide) (by decide)
  norm_num at bad

theorem no_seed_79955111182337 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 79955111182337) (hd : 79955111182337 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h79955111182337 := seed 79955111182337 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 79955111182337 h79955111182337 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_81604378624001 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 81604378624001) (hd : 81604378624001 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h81604378624001 := seed 81604378624001 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 81604378624001 h81604378624001 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_82944408420353 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 82944408420353) (hd : 82944408420353 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h82944408420353 := seed 82944408420353 hq (by decide) (by decide) hd
  have h13 := child 13 (by norm_num) (by decide) (by decide) 82944408420353 h82944408420353 (by decide)
  have bad := unique 7 (by norm_num) (by decide) (by decide) 13 h13 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_84078279786497 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 84078279786497) (hd : 84078279786497 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h84078279786497 := seed 84078279786497 hq (by decide) (by decide) hd
  have h19 := child 19 (by norm_num) (by decide) (by decide) 84078279786497 h84078279786497 (by decide)
  have h89 := child 89 (by norm_num) (by decide) (by decide) 84078279786497 h84078279786497 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 89 h89 19 h19 (by decide) (by decide)
  norm_num at bad

theorem no_seed_85418309582849 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 85418309582849) (hd : 85418309582849 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h85418309582849 := seed 85418309582849 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 85418309582849 h85418309582849 (by decide)

theorem no_seed_87067577024513 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 87067577024513) (hd : 87067577024513 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h87067577024513 := seed 87067577024513 hq (by decide) (by decide) hd
  have h199 := child 199 (by norm_num) (by decide) (by decide) 87067577024513 h87067577024513 (by decide)
  exact squarefree 5 (by norm_num) (by decide) (by decide) 199 h199 (by decide)

theorem no_seed_87170656239617 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 87170656239617) (hd : 87170656239617 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h87170656239617 := seed 87170656239617 hq (by decide) (by decide) hd
  exact squarefree 7 (by norm_num) (by decide) (by decide) 87170656239617 h87170656239617 (by decide)

theorem no_seed_89541478187009 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 89541478187009) (hd : 89541478187009 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h89541478187009 := seed 89541478187009 hq (by decide) (by decide) hd
  have h116993 := child 116993 prime_116993 (by decide) (by decide) 89541478187009 h89541478187009 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 116993 h116993 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_90056874262529 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 90056874262529) (hd : 90056874262529 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h90056874262529 := seed 90056874262529 hq (by decide) (by decide) hd
  have bad := unique 7 (by norm_num) (by decide) (by decide) 90056874262529 h90056874262529 83 h83 (by decide) (by decide)
  norm_num at bad

theorem no_seed_90881507983361 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 90881507983361) (hd : 90881507983361 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h90881507983361 := seed 90881507983361 hq (by decide) (by decide) hd
  have h227 := child 227 (by norm_num) (by decide) (by decide) 90881507983361 h90881507983361 (by decide)
  have h929 := child 929 (by norm_num) (by decide) (by decide) 90881507983361 h90881507983361 (by decide)
  have h19 := child 19 (by norm_num) (by decide) (by decide) 227 h227 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 19 h19 929 h929 (by decide) (by decide)
  norm_num at bad

theorem no_seed_93149250715649 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 93149250715649) (hd : 93149250715649 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h93149250715649 := seed 93149250715649 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 93149250715649 h93149250715649 (by decide)

theorem no_seed_95726231093249 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 95726231093249) (hd : 95726231093249 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h95726231093249 := seed 95726231093249 hq (by decide) (by decide) hd
  exact squarefree 5 (by norm_num) (by decide) (by decide) 95726231093249 h95726231093249 (by decide)

theorem no_seed_95932389523457 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 95932389523457) (hd : 95932389523457 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h95932389523457 := seed 95932389523457 hq (by decide) (by decide) hd
  have bad := unique 17 (by norm_num) (by decide) (by decide) 95932389523457 h95932389523457 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_96757023244289 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 96757023244289) (hd : 96757023244289 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h96757023244289 := seed 96757023244289 hq (by decide) (by decide) hd
  have h859 := child 859 (by norm_num) (by decide) (by decide) 96757023244289 h96757023244289 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 859 h859 96757023244289 h96757023244289 (by decide) (by decide)
  norm_num at bad

theorem no_seed_98406290685953 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 98406290685953) (hd : 98406290685953 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h98406290685953 := seed 98406290685953 hq (by decide) (by decide) hd
  have h3429029573 := child 3429029573 prime_3429029573 (by decide) (by decide) 98406290685953 h98406290685953 (by decide)
  have bad := unique 17 (by norm_num) (by decide) (by decide) 3429029573 h3429029573 67 h67 (by decide) (by decide)
  norm_num at bad

theorem no_seed_99334003621889 {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : Nat.Prime 99334003621889) (hd : 99334003621889 ∣ 2^a+1) : False := by
  obtain ⟨child,seed,unique,_,_,squarefree,_,coreFree⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  obtain ⟨h67,h661,h17,h331,h83,h7⟩ := core_members hP E
  have h99334003621889 := seed 99334003621889 hq (by decide) (by decide) hd
  have h79 := child 79 (by norm_num) (by decide) (by decide) 99334003621889 h99334003621889 (by decide)
  have bad := unique 5 (by norm_num) (by decide) (by decide) 79 h79 99334003621889 h99334003621889 (by decide) (by decide)
  norm_num at bad
def candidates : List ℕ := [2027224563713,2748779069441,4294967296001,5119601016833,5841155522561,6150393167873,6768868458497,7799660609537,8624294330369,10479720202241,10685878632449,12025908428801,12232066859009,16561393893377,17076789968897,18519898980353,18726057410561,19035295055873,19756849561601,20581483282433,22643067584513,22746146799617,23364622090241,24807731101697,25632364822529,26456998543361,27281632264193,27384711479297,27797028339713,28930899705857,32332513804289,33466385170433,34187939676161,34703335751681,35012573396993,35424890257409,36455682408449,36661840838657,37177236914177,37486474559489,37589553774593,38723425140737,40785009442817,41197326303233,42846593744897,42949672960001,45732811767809,50474455662593,50577534877697,51608327028737,54185307406337,54803782696961,55525337202689,56040733278209,56556129353729,56865366999041,58926951301121,60163901882369,60266981097473,62328565399553,62534723829761,64493228916737,65008624992257,65936337928193,69234872811521,71193377898497,71296457113601,71502615543809,72533407694849,72636486909953,74182675136513,74698071212033,75316546502657,75831942578177,77996606095361,78718160601089,79748952752129,79955111182337,81604378624001,82944408420353,84078279786497,85418309582849,87067577024513,87170656239617,89541478187009,90056874262529,90881507983361,93149250715649,95726231093249,95932389523457,96757023244289,98406290685953,99334003621889]
def rows : List (ℕ × ℕ) := [(68719476737,17),(171798691841,7),(274877906945,5),(377957122049,13),(481036337153,166609),(584115552257,19),(687194767361,47),(790273982465,5),(893353197569,7),(996432412673,25247),(1099511627777,257),(1202590842881,37),(1305670057985,5),(1408749273089,29),(1511828488193,43),(1614907703297,7),(1717986918401,13),(1821066133505,5),(1924145348609,11),(2027224563713,0),(2130303778817,131),(2233382993921,108587),(2336462209025,5),(2439541424129,59),(2542620639233,19),(2645699854337,14747),(2748779069441,0),(2851858284545,5),(2954937499649,23),(3058016714753,7),(3161095929857,31),(3264175144961,35603),(3367254360065,5),(3470333575169,107),(3573412790273,17),(3676492005377,109),(3779571220481,7),(3882650435585,5),(3985729650689,811),(4088808865793,2213),(4191888080897,11),(4294967296001,0),(4398046511105,5),(4501125726209,7),(4604204941313,283),(4707284156417,77369),(4810363371521,383),(4913442586625,5),(5016521801729,37),(5119601016833,0),(5222680231937,7),(5325759447041,11),(5428838662145,5),(5531917877249,47),(5634997092353,139),(5738076307457,13),(5841155522561,0),(5944234737665,5),(6047313952769,2659),(6150393167873,0),(6253472382977,17737),(6356551598081,31),(6459630813185,5),(6562710028289,41113),(6665789243393,7),(6768868458497,0),(6871947673601,89),(6975026888705,5),(7078106103809,13),(7181185318913,53),(7284264534017,71),(7387343749121,7),(7490422964225,5),(7593502179329,11),(7696581394433,23),(7799660609537,0),(7902739824641,83),(8005819039745,5),(8108898254849,7),(8211977469953,173),(8315056685057,57689),(8418135900161,13),(8521215115265,5),(8624294330369,0),(8727373545473,11),(8830452760577,7),(8933531975681,1867),(9036611190785,5),(9139690405889,309031),(9242769620993,5303),(9345848836097,199),(9448928051201,463807),(9552007266305,5),(9655086481409,103),(9758165696513,13),(9861244911617,11),(9964324126721,73),(10067403341825,5),(10170482556929,41),(10273561772033,7),(10376640987137,19),(10479720202241,0),(10582799417345,5),(10685878632449,0),(10788957847553,1229),(10892037062657,2399),(10995116277761,7),(11098195492865,5),(11201274707969,61),(11304353923073,478207),(11407433138177,66361),(11510512353281,151),(11613591568385,5),(11716670783489,7),(11819749998593,97),(11922829213697,101),(12025908428801,0),(12128987643905,5),(12232066859009,0),(12335146074113,17),(12438225289217,7),(12541304504321,15809),(12644383719425,5),(12747462934529,31),(12850542149633,4673),(12953621364737,179),(13056700579841,127),(13159779794945,5),(13262859010049,11),(13365938225153,29),(13469017440257,259429),(13572096655361,661),(13675175870465,5),(13778255085569,13),(13881334300673,7),(13984413515777,211),(14087492730881,17),(14190571945985,5),(14293651161089,19),(14396730376193,11),(14499809591297,107),(14602888806401,7),(14705968021505,5),(14809047236609,23),(14912126451713,109),(15015205666817,2467),(15118284881921,13),(15221364097025,5),(15324443312129,7),(15427522527233,172441),(15530601742337,11),(15633680957441,131),(15736760172545,5),(15839839387649,17),(15942918602753,31),(16045997817857,7),(16149077032961,4073),(16252156248065,5),(16355235463169,29),(16458314678273,13),(16561393893377,0),(16664473108481,11),(16767552323585,5),(16870631538689,28559),(16973710753793,157),(17076789968897,0),(17179869184001,23),(17282948399105,5),(17386027614209,1171),(17489106829313,7),(17592186044417,17),(17695265259521,3631),(17798344474625,5),(17901423689729,349),(18004502904833,4603),(18107582119937,53),(18210661335041,7),(18313740550145,5),(18416819765249,761),(18519898980353,0),(18622978195457,41),(18726057410561,0),(18829136625665,5),(18932215840769,7),(19035295055873,0),(19138374270977,13),(19241453486081,43),(19344532701185,5),(19447611916289,7727),(19550691131393,23),(19653770346497,7),(19756849561601,0),(19859928776705,5),(19963007991809,139),(20066087206913,11),(20169166422017,19),(20272245637121,37),(20375324852225,5),(20478404067329,13),(20581483282433,0),(20684562497537,59),(20787641712641,293),(20890720927745,5),(20993800142849,4643),(21096879357953,7),(21199958573057,11),(21303037788161,67),(21406117003265,5),(21509196218369,4547),(21612275433473,430277),(21715354648577,1249),(21818433863681,7),(21921513078785,5),(22024592293889,467),(22127671508993,19),(22230750724097,1287173),(22333829939201,11),(22436909154305,5),(22539988369409,7),(22643067584513,0),(22746146799617,0),(22849226014721,17),(22952305229825,5),(23055384444929,1051),(23158463660033,13),(23261542875137,7),(23364622090241,0),(23467701305345,5),(23570780520449,53),(23673859735553,43),(23776938950657,61),(23880018165761,79),(23983097380865,5),(24086176595969,19),(24189255811073,3943),(24292335026177,23),(24395414241281,607),(24498493456385,5),(24601572671489,11),(24704651886593,7),(24807731101697,0),(24910810316801,47),(25013889531905,5),(25116968747009,491),(25220047962113,89),(25323127177217,29),(25426206392321,7),(25529285607425,5),(25632364822529,0),(25735444037633,11),(25838523252737,13),(25941602467841,227),(26044681682945,5),(26147760898049,7),(26250840113153,311),(26353919328257,17),(26456998543361,0),(26560077758465,5),(26663156973569,23),(26766236188673,59),(26869315403777,7),(26972394618881,1237),(27075473833985,5),(27178553049089,13),(27281632264193,0),(27384711479297,0),(27487790694401,561797),(27590869909505,5),(27693949124609,113),(27797028339713,0),(27900107554817,37),(28003186769921,11),(28106265985025,5),(28209345200129,67),(28312424415233,7),(28415503630337,4493),(28518582845441,13),(28621662060545,5),(28724741275649,31),(28827820490753,5867),(28930899705857,0),(29033978920961,7),(29137058136065,5),(29240137351169,71),(29343216566273,683),(29446295781377,3371),(29549374996481,359),(29652454211585,5),(29755533426689,7),(29858612641793,13),(29961691856897,19),(30064771072001,61),(30167850287105,5),(30270929502209,11),(30374008717313,1553),(30477087932417,7),(30580167147521,119689),(30683246362625,5),(30786325577729,708493),(30889404792833,103),(30992484007937,163),(31095563223041,44267),(31198642438145,5),(31301721653249,29),(31404800868353,11),(31507880083457,197),(31610959298561,17),(31714038513665,5),(31817117728769,97),(31920196943873,7),(32023276158977,79),(32126355374081,263),(32229434589185,5),(32332513804289,0),(32435593019393,247547),(32538672234497,11),(32641751449601,7),(32744830664705,5),(32847909879809,59),(32950989094913,41911),(33054068310017,677),(33157147525121,157),(33260226740225,5),(33363305955329,7),(33466385170433,0),(33569464385537,83),(33672543600641,11),(33775622815745,5),(33878702030849,13),(33981781245953,7237),(34084860461057,7),(34187939676161,0),(34291018891265,5),(34394098106369,89),(34497177321473,53),(34600256536577,47),(34703335751681,0),(34806414966785,5),(34909494181889,149),(35012573396993,0),(35115652612097,17),(35218731827201,13),(35321811042305,5),(35424890257409,0),(35527969472513,7),(35631048687617,431),(35734127902721,211),(35837207117825,5),(35940286332929,11),(36043365548033,409),(36146444763137,23),(36249523978241,7),(36352603193345,5),(36455682408449,0),(36558761623553,13),(36661840838657,0),(36764920053761,1439),(36867999268865,5),(36971078483969,7),(37074157699073,11),(37177236914177,0),(37280316129281,29),(37383395344385,5),(37486474559489,0),(37589553774593,0),(37692632989697,7),(37795712204801,19),(37898791419905,5),(38001870635009,577),(38104949850113,32779),(38208029065217,11),(38311108280321,31),(38414187495425,5),(38517266710529,23),(38620345925633,17),(38723425140737,0),(38826504355841,620603),(38929583570945,5),(39032662786049,5447669),(39135742001153,7),(39238821216257,13),(39341900431361,11),(39444979646465,5),(39548058861569,9001),(39651138076673,4507),(39754217291777,19),(39857296506881,7),(39960375721985,5),(40063454937089,73),(40166534152193,79),(40269613367297,29),(40372692582401,17),(40475771797505,5),(40578851012609,7),(40681930227713,6397),(40785009442817,0),(40888088657921,23),(40991167873025,5),(41094247088129,563),(41197326303233,0),(41300405518337,7),(41403484733441,43),(41506563948545,5),(41609643163649,11),(41712722378753,19),(41815801593857,97),(41918880808961,13),(42021960024065,5),(42125039239169,17),(42228118454273,2699),(42331197669377,9181),(42434276884481,1559),(42537356099585,5),(42640435314689,61),(42743514529793,7),(42846593744897,0),(42949672960001,0),(43052752175105,5),(43155831390209,37),(43258910605313,13),(43361989820417,591863),(43465069035521,7),(43568148250625,5),(43671227465729,19),(43774306680833,311027),(43877385895937,11),(43980465111041,41),(44083544326145,5),(44186623541249,7),(44289702756353,47),(44392781971457,46771),(44495861186561,3607),(44598940401665,5),(44702019616769,31),(44805098831873,3137),(44908178046977,7),(45011257262081,11),(45114336477185,5),(45217415692289,1609),(45320494907393,5577997),(45423574122497,53),(45526653337601,449),(45629732552705,5),(45732811767809,0),(45835890982913,43),(45938970198017,13),(46042049413121,2741),(46145128628225,5),(46248207843329,29),(46351287058433,7),(46454366273537,6414073),(46557445488641,331),(46660524703745,5),(46763603918849,10069),(46866683133953,62057),(46969762349057,37),(47072841564161,7),(47175920779265,5),(47278999994369,11),(47382079209473,17),(47485158424577,229),(47588237639681,19),(47691316854785,5),(47794396069889,7),(47897475284993,31),(48000554500097,23),(48103633715201,4523),(48206712930305,5),(48309792145409,79),(48412871360513,11),(48515950575617,7),(48619029790721,13),(48722109005825,5),(48825188220929,115343),(48928267436033,61),(49031346651137,4080239),(49134425866241,17),(49237505081345,5),(49340584296449,157),(49443663511553,137),(49546742726657,11),(49649821941761,4463),(49752901156865,5),(49855980371969,179),(49959059587073,7),(50062138802177,1962409),(50165218017281,5477),(50268297232385,5),(50371376447489,23),(50474455662593,0),(50577534877697,0),(50680614092801,7),(50783693307905,5),(50886772523009,17),(50989851738113,113),(51092930953217,31),(51196010168321,71),(51299089383425,5),(51402168598529,7),(51505247813633,19),(51608327028737,0),(51711406243841,719),(51814485458945,5),(51917564674049,849763),(52020643889153,9733),(52123723104257,7),(52226802319361,29),(52329881534465,5),(52432960749569,41),(52536039964673,6143),(52639119179777,13),(52742198394881,23),(52845277609985,5),(52948356825089,11),(53051436040193,3947),(53154515255297,105227),(53257594470401,371389),(53360673685505,5),(53463752900609,19),(53566832115713,7),(53669911330817,738937),(53772990545921,2352557),(53876069761025,5),(53979148976129,13),(54082228191233,11),(54185307406337,0),(54288386621441,7),(54391465836545,5),(54494545051649,3833),(54597624266753,37),(54700703481857,43),(54803782696961,0),(54906861912065,5),(55009941127169,7),(55113020342273,23),(55216099557377,11),(55319178772481,13),(55422257987585,5),(55525337202689,0),(55628416417793,251),(55731495632897,7),(55834574848001,67),(55937654063105,5),(56040733278209,0),(56143812493313,17),(56246891708417,4679),(56349970923521,11),(56453050138625,5),(56556129353729,0),(56659208568833,13),(56762287783937,313),(56865366999041,0),(56968446214145,5),(57071525429249,6553),(57174604644353,7),(57277683859457,167),(57380763074561,19),(57483842289665,5),(57586921504769,1019),(57690000719873,1660727),(57793079934977,829),(57896159150081,7),(57999238365185,5),(58102317580289,1123),(58205396795393,29),(58308476010497,311),(58411555225601,37),(58514634440705,5),(58617713655809,7),(58720792870913,379),(58823872086017,47),(58926951301121,0),(59030030516225,5),(59133109731329,43),(59236188946433,83),(59339268161537,7),(59442347376641,401),(59545426591745,5),(59648505806849,17),(59751585021953,11),(59854664237057,23),(59957743452161,31259),(60060822667265,5),(60163901882369,0),(60266981097473,0),(60370060312577,1487),(60473139527681,138793),(60576218742785,5),(60679297957889,13),(60782377172993,7),(60885456388097,11),(60988535603201,463),(61091614818305,5),(61194694033409,29),(61297773248513,19),(61400852463617,17),(61503931678721,7),(61607010893825,5),(61710090108929,173),(61813169324033,53),(61916248539137,89),(62019327754241,11),(62122406969345,5),(62225486184449,7),(62328565399553,0),(62431644614657,15937),(62534723829761,0),(62637803044865,5),(62740882259969,67),(62843961475073,503),(62947040690177,7),(63050119905281,1741),(63153199120385,5),(63256278335489,19),(63359357550593,13),(63462436765697,2917),(63565515980801,43),(63668595195905,5),(63771674411009,55849),(63874753626113,31),(63977832841217,101),(64080912056321,1493),(64183991271425,5),(64287070486529,11),(64390149701633,7),(64493228916737,0),(64596308131841,23),(64699387346945,5),(64802466562049,1181),(64905545777153,17),(65008624992257,0),(65111704207361,7),(65214783422465,5),(65317862637569,15973),(65420941852673,11),(65524021067777,157),(65627100282881,149),(65730179497985,5),(65833258713089,7),(65936337928193,0),(66039417143297,13),(66142496358401,453377),(66245575573505,5),(66348654788609,10979),(66451734003713,941),(66554813218817,7),(66657892433921,17),(66760971649025,5),(66864050864129,421),(66967130079233,23),(67070209294337,31),(67173288509441,19),(67276367724545,5),(67379446939649,13),(67482526154753,25343),(67585605369857,1667),(67688684584961,11),(67791763800065,5),(67894843015169,6196079),(67997922230273,7),(68101001445377,4799),(68204080660481,787),(68307159875585,5),(68410239090689,17),(68513318305793,47),(68616397520897,3469),(68719476736001,7),(68822555951105,5),(68925635166209,1307),(69028714381313,653),(69131793596417,19),(69234872811521,0),(69337952026625,5),(69441031241729,7),(69544110456833,4831),(69647189671937,67),(69750268887041,619),(69853348102145,5),(69956427317249,11),(70059506532353,13),(70162585747457,7),(70265664962561,31),(70368744177665,5),(70471823392769,407857),(70574902607873,271),(70677981822977,6007),(70781061038081,1455119),(70884140253185,5),(70987219468289,2371),(71090298683393,11),(71193377898497,0),(71296457113601,0),(71399536328705,5),(71502615543809,0),(71605694758913,7),(71708773974017,23),(71811853189121,97),(71914932404225,5),(72018011619329,887),(72121090834433,197),(72224170049537,11),(72327249264641,7),(72430328479745,5),(72533407694849,0),(72636486909953,0),(72739566125057,13),(72842645340161,2063),(72945724555265,5),(73048803770369,7),(73151882985473,29),(73254962200577,3623267),(73358041415681,11),(73461120630785,5),(73564199845889,41),(73667279060993,17),(73770358276097,7),(73873437491201,1063),(73976516706305,5),(74079595921409,13),(74182675136513,0),(74285754351617,113),(74388833566721,101),(74491912781825,5),(74594991996929,191),(74698071212033,0),(74801150427137,1297),(74904229642241,1117),(75007308857345,5),(75110388072449,2954179),(75213467287553,7),(75316546502657,0),(75419625717761,13),(75522704932865,5),(75625784147969,11),(75728863363073,491),(75831942578177,0),(75935021793281,7),(76038101008385,5),(76141180223489,29),(76244259438593,4801),(76347338653697,83),(76450417868801,23),(76553497083905,5),(76656576299009,7),(76759655514113,11),(76862734729217,43),(76965813944321,19),(77068893159425,5),(77171972374529,17),(77275051589633,139),(77378130804737,7),(77481210019841,37),(77584289234945,5),(77687368450049,73),(77790447665153,41),(77893526880257,11),(77996606095361,0),(78099685310465,5),(78202764525569,47),(78305843740673,3203),(78408922955777,7541),(78512002170881,127),(78615081385985,5),(78718160601089,0),(78821239816193,7),(78924319031297,17),(79027398246401,11),(79130477461505,5),(79233556676609,211),(79336635891713,541),(79439715106817,13),(79542794321921,7),(79645873537025,5),(79748952752129,0),(79852031967233,31),(79955111182337,0),(80058190397441,431),(80161269612545,5),(80264348827649,7),(80367428042753,61),(80470507257857,71),(80573586472961,257),(80676665688065,5),(80779744903169,13),(80882824118273,19),(80985903333377,7),(81088982548481,2786741),(81192061763585,5),(81295140978689,11),(81398220193793,163),(81501299408897,59),(81604378624001,0),(81707457839105,5),(81810537054209,97),(81913616269313,16603),(82016695484417,41),(82119774699521,13),(82222853914625,5),(82325933129729,109),(82429012344833,7),(82532091559937,193),(82635170775041,8233),(82738249990145,5),(82841329205249,19),(82944408420353,0),(83047487635457,31),(83150566850561,7),(83253646065665,5),(83356725280769,62459),(83459804495873,13),(83562883710977,11),(83665962926081,53),(83769042141185,5),(83872121356289,7),(83975200571393,103),(84078279786497,0),(84181359001601,17),(84284438216705,5),(84387517431809,977513),(84490596646913,2160841),(84593675862017,7),(84696755077121,11),(84799834292225,5),(84902913507329,83),(85005992722433,317),(85109071937537,29),(85212151152641,73),(85315230367745,5),(85418309582849,0),(85521388797953,119099),(85624468013057,3659),(85727547228161,43),(85830626443265,5),(85933705658369,17),(86036784873473,7),(86139864088577,13),(86242943303681,31),(86346022518785,5),(86449101733889,283193),(86552180948993,2760673),(86655260164097,61),(86758339379201,7),(86861418594305,5),(86964497809409,11),(87067577024513,0),(87170656239617,0),(87273735454721,487),(87376814669825,5),(87479893884929,7),(87582973100033,59),(87686052315137,17),(87789131530241,71),(87892210745345,5),(87995289960449,5741),(88098369175553,11),(88201448390657,7),(88304527605761,23),(88407606820865,5),(88510686035969,673),(88613765251073,911),(88716844466177,19),(88819923681281,13),(88923002896385,5),(89026082111489,79),(89129161326593,53),(89232240541697,11),(89335319756801,151),(89438398971905,5),(89541478187009,0),(89644557402113,7),(89747636617217,40129),(89850715832321,349),(89953795047425,5),(90056874262529,0),(90159953477633,13),(90263032692737,1877),(90366111907841,7),(90469191122945,5),(90572270338049,6803),(90675349553153,19),(90778428768257,180337),(90881507983361,0),(90984587198465,5),(91087666413569,7),(91190745628673,17),(91293824843777,593),(91396904058881,199),(91499983273985,5),(91603062489089,127),(91706141704193,107),(91809220919297,7),(91912300134401,3905911),(92015379349505,5),(92118458564609,283),(92221537779713,1669),(92324616994817,3359),(92427696209921,197),(92530775425025,5),(92633854640129,11),(92736933855233,37),(92840013070337,13),(92943092285441,17),(93046171500545,5),(93149250715649,0),(93252329930753,7),(93355409145857,2120957),(93458488360961,83),(93561567576065,5),(93664646791169,59),(93767726006273,11),(93870805221377,205589),(93973884436481,7),(94076963651585,5),(94180042866689,13),(94283122081793,191),(94386201296897,2731),(94489280512001,457),(94592359727105,5),(94695438942209,7),(94798518157313,13043),(94901597372417,11),(95004676587521,1319),(95107755802625,5),(95210835017729,101),(95313914232833,255733),(95416993447937,7),(95520072663041,13),(95623151878145,5),(95726231093249,0),(95829310308353,31),(95932389523457,0),(96035468738561,11),(96138547953665,5),(96241627168769,1511),(96344706383873,149),(96447785598977,17),(96550864814081,19),(96653944029185,5),(96757023244289,0),(96860102459393,7),(96963181674497,803939),(97066260889601,29),(97169340104705,5),(97272419319809,67),(97375498534913,173),(97478577750017,577),(97581656965121,7),(97684736180225,5),(97787815395329,23),(97890894610433,157),(97993973825537,195353),(98097053040641,433093),(98200132255745,5),(98303211470849,7),(98406290685953,0),(98509369901057,19),(98612449116161,89),(98715528331265,5),(98818607546369,1014029),(98921686761473,41),(99024765976577,7),(99127845191681,563),(99230924406785,5),(99334003621889,0),(99437082836993,11),(99540162052097,13),(99643241267201,587),(99746320482305,5),(99849399697409,773),(99952478912513,17)]
def valid (r : ℕ × ℕ) : Bool :=
  candidates.contains r.1 || (decide (1<r.2) && decide (r.2<r.1) && decide (r.1%r.2=0))
set_option maxHeartbeats 0 in
theorem rows_cover : rows.map Prod.fst = (List.range 970).map (fun j => 34359738368*(3*j+2)+1) := by decide +kernel
set_option maxHeartbeats 0 in
theorem rows_valid : rows.all valid = true := by decide +kernel

theorem coverage (j : ℕ) (hj : j<970) :
    let q := 34359738368*(3*j+2)+1
    q ∈ candidates ∨ ∃ w, 1<w ∧ w<q ∧ q%w=0 := by
  have mem : 34359738368*(3*j+2)+1 ∈ rows.map Prod.fst := by
    rw [rows_cover]
    exact List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩
  obtain ⟨⟨q,w⟩,hr,eq⟩ := List.mem_map.mp mem
  change q = 34359738368*(3*j+2)+1 at eq
  subst q
  have good := (List.all_eq_true.mp rows_valid) _ hr
  have test : 34359738368*(3*j+2)+1 ∈ candidates ∨
      (1<w ∧ w<34359738368*(3*j+2)+1 ∧ (34359738368*(3*j+2)+1)%w=0) := by
    simpa [valid,and_assoc] using good
  exact test.elim Or.inl (fun h => Or.inr ⟨w,h⟩)

theorem no_candidate_seed {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : q.Prime) (hd : q ∣ 2^a+1) (hmem : q ∈ candidates) : False := by
  simp only [candidates,List.mem_cons,List.mem_nil_iff,or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_seed_2027224563713 hP E hq hd
  · exact no_seed_2748779069441 hP E hq hd
  · exact no_seed_4294967296001 hP E hq hd
  · exact no_seed_5119601016833 hP E hq hd
  · exact no_seed_5841155522561 hP E hq hd
  · exact no_seed_6150393167873 hP E hq hd
  · exact no_seed_6768868458497 hP E hq hd
  · exact no_seed_7799660609537 hP E hq hd
  · exact no_seed_8624294330369 hP E hq hd
  · exact no_seed_10479720202241 hP E hq hd
  · exact no_seed_10685878632449 hP E hq hd
  · exact no_seed_12025908428801 hP E hq hd
  · exact no_seed_12232066859009 hP E hq hd
  · exact no_seed_16561393893377 hP E hq hd
  · exact no_seed_17076789968897 hP E hq hd
  · exact no_seed_18519898980353 hP E hq hd
  · exact no_seed_18726057410561 hP E hq hd
  · exact no_seed_19035295055873 hP E hq hd
  · exact no_seed_19756849561601 hP E hq hd
  · exact no_seed_20581483282433 hP E hq hd
  · exact no_seed_22643067584513 hP E hq hd
  · exact no_seed_22746146799617 hP E hq hd
  · exact no_seed_23364622090241 hP E hq hd
  · exact no_seed_24807731101697 hP E hq hd
  · exact no_seed_25632364822529 hP E hq hd
  · exact no_seed_26456998543361 hP E hq hd
  · exact no_seed_27281632264193 hP E hq hd
  · exact no_seed_27384711479297 hP E hq hd
  · exact no_seed_27797028339713 hP E hq hd
  · exact no_seed_28930899705857 hP E hq hd
  · exact no_seed_32332513804289 hP E hq hd
  · exact no_seed_33466385170433 hP E hq hd
  · exact no_seed_34187939676161 hP E hq hd
  · exact no_seed_34703335751681 hP E hq hd
  · exact no_seed_35012573396993 hP E hq hd
  · exact no_seed_35424890257409 hP E hq hd
  · exact no_seed_36455682408449 hP E hq hd
  · exact no_seed_36661840838657 hP E hq hd
  · exact no_seed_37177236914177 hP E hq hd
  · exact no_seed_37486474559489 hP E hq hd
  · exact no_seed_37589553774593 hP E hq hd
  · exact no_seed_38723425140737 hP E hq hd
  · exact no_seed_40785009442817 hP E hq hd
  · exact no_seed_41197326303233 hP E hq hd
  · exact no_seed_42846593744897 hP E hq hd
  · exact no_seed_42949672960001 hP E hq hd
  · exact no_seed_45732811767809 hP E hq hd
  · exact no_seed_50474455662593 hP E hq hd
  · exact no_seed_50577534877697 hP E hq hd
  · exact no_seed_51608327028737 hP E hq hd
  · exact no_seed_54185307406337 hP E hq hd
  · exact no_seed_54803782696961 hP E hq hd
  · exact no_seed_55525337202689 hP E hq hd
  · exact no_seed_56040733278209 hP E hq hd
  · exact no_seed_56556129353729 hP E hq hd
  · exact no_seed_56865366999041 hP E hq hd
  · exact no_seed_58926951301121 hP E hq hd
  · exact no_seed_60163901882369 hP E hq hd
  · exact no_seed_60266981097473 hP E hq hd
  · exact no_seed_62328565399553 hP E hq hd
  · exact no_seed_62534723829761 hP E hq hd
  · exact no_seed_64493228916737 hP E hq hd
  · exact no_seed_65008624992257 hP E hq hd
  · exact no_seed_65936337928193 hP E hq hd
  · exact no_seed_69234872811521 hP E hq hd
  · exact no_seed_71193377898497 hP E hq hd
  · exact no_seed_71296457113601 hP E hq hd
  · exact no_seed_71502615543809 hP E hq hd
  · exact no_seed_72533407694849 hP E hq hd
  · exact no_seed_72636486909953 hP E hq hd
  · exact no_seed_74182675136513 hP E hq hd
  · exact no_seed_74698071212033 hP E hq hd
  · exact no_seed_75316546502657 hP E hq hd
  · exact no_seed_75831942578177 hP E hq hd
  · exact no_seed_77996606095361 hP E hq hd
  · exact no_seed_78718160601089 hP E hq hd
  · exact no_seed_79748952752129 hP E hq hd
  · exact no_seed_79955111182337 hP E hq hd
  · exact no_seed_81604378624001 hP E hq hd
  · exact no_seed_82944408420353 hP E hq hd
  · exact no_seed_84078279786497 hP E hq hd
  · exact no_seed_85418309582849 hP E hq hd
  · exact no_seed_87067577024513 hP E hq hd
  · exact no_seed_87170656239617 hP E hq hd
  · exact no_seed_89541478187009 hP E hq hd
  · exact no_seed_90056874262529 hP E hq hd
  · exact no_seed_90881507983361 hP E hq hd
  · exact no_seed_93149250715649 hP E hq hd
  · exact no_seed_95726231093249 hP E hq hd
  · exact no_seed_95932389523457 hP E hq hd
  · exact no_seed_96757023244289 hP E hq hd
  · exact no_seed_98406290685953 hP E hq hd
  · exact no_seed_99334003621889 hP E hq hd

private theorem residue_two (r : ℕ) (hr : r<3) (hm : ((2*r)%3+1)%3=2) : r=2 := by omega
private theorem quotient_bound (k : ℕ) (hb : k≤2910) (hr : k%3=2) : k/3<970 := by omega

theorem admissible_index {q : ℕ} (hq : 2≤q) (ho : 2^35 ∣ q-1)
    (h3 : q%3=2) (small : q≤100000000000000) :
    ∃ j : ℕ, j<970 ∧ q=34359738368*(3*j+2)+1 := by
  obtain ⟨k,hk⟩ := ho
  norm_num at hk
  have repr : q=34359738368*k+1 := by
    calc q = (q-1)+1 := (Nat.sub_add_cancel (hq.trans' (by decide : 1≤2))).symm
         _ = 34359738368*k+1 := by rw [hk]
  have hs : 34359738368*k+1 ≤ 100000000000000 := by simpa only [←repr] using small
  have hm : 34359738368*k ≤ 100000000000000 := (Nat.le_succ _).trans hs
  have bound : k ≤ 100000000000000/34359738368 :=
    (Nat.le_div_iff_mul_le (by decide : 0<34359738368)).mpr (by simpa only [Nat.mul_comm] using hm)
  norm_num at bound
  have residue : ((2*(k%3))%3+1)%3=2 := by
    simpa [repr,Nat.add_mod,Nat.mul_mod] using h3
  have kr := residue_two (k%3) (Nat.mod_lt k (by decide)) residue
  have form : k=3*(k/3)+2 := by
    simpa only [kr,Nat.add_comm] using (Nat.mod_add_div k 3).symm
  refine ⟨k/3,quotient_bound k bound kr,?_⟩
  rw [←form]
  exact repr

theorem seed_gt {a q : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (hq : q.Prime) (hd : q ∣ 2^a+1) (horder : 2^35 ∣ q-1) (h3 : q%3=2) :
    100000000000000 < q := by
  by_contra! small
  obtain ⟨j,hj,repr⟩ := admissible_index hq.two_le horder h3 small
  have test := coverage j hj
  dsimp only at test
  rw [← repr] at test
  rcases test with mem | ⟨w,lo,hi,div⟩
  · exact no_candidate_seed hP E hq hd mem
  · have dv := Nat.dvd_of_mod_eq_zero div
    rcases (Nat.dvd_prime hq).mp dv with one | eq
    · exact (ne_of_gt lo) one
    · exact (ne_of_lt hi) eq

#print axioms seed_gt
end HighElevenSeedBound

-- Root lemmas by @jaredwilder: same-problem notes #223802 and #223811.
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

theorem exists_prime_mod3 : ∀ N : ℕ, N % 3 = 2 → ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    have h3 : N.minFac % 3 ≠ 0 := by
      intro h
      have : 3 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
      omega
    by_cases h2 : N.minFac % 3 = 2
    · exact ⟨_, hq, hqd, h2⟩
    · have h1 : N.minFac % 3 = 1 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 3 = 2 := by
        have : (N.minFac * k) % 3 = 2 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at this
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩
set_option maxHeartbeats 3000000 in
theorem big_root {a : ℕ} (ha : 2^33 ∣ a) (ha0 : 0 < a) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^a+1 ∧ 2^35 ∣ q-1 ∧ 2^35 < q ∧ 3 ∣ q+1 := by
  have h2 : 2 ∣ a := dvd_trans (dvd_pow_self 2 (by decide : 33 ≠ 0) : 2 ∣ 2^33) ha
  obtain ⟨k,hk⟩ := h2
  have hm : ∀ j : ℕ, (2^2)^j % 3 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
  have hmod : (2^a+1) % 3 = 2 := by
    rw [hk,pow_mul,Nat.add_mod,hm]
  obtain ⟨q,hq,hd,hq3⟩ := exists_prime_mod3 _ hmod
  have hq2 : q ≠ 2 := by
    intro h
    subst q
    have hpow : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right hpow).mp hd
    omega
  have horder := root_order_sharp hq hq2 ha hd
  have hpos : 0 < q-1 := by have := hq.two_le; omega
  have hle := Nat.le_of_dvd hpos horder
  refine ⟨q,hq,hd,horder, ?_, ?_⟩
  · exact lt_of_le_of_lt hle (Nat.sub_lt (Nat.zero_lt_of_lt hq.one_lt) (by decide))
  · omega
end HighElevenRoots

namespace HighElevenSeedBound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem mod3_of_dvd_succ {q : ℕ} (h : 3 ∣ q+1) : q%3=2 := by omega

theorem unitary_large_charged_seed {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (ha : 2^33 ∣ padicValNat 2 n) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ q ∣ 2^(padicValNat 2 n)+1 ∧
      100000000000000 < q ∧ 3 ∣ q+1 ∧ 2^35 ∣ q-1 := by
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
  have ha0 : 0 < padicValNat 2 n := by
    have h := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
    rwa [Nat.factorization_def n Nat.prime_two] at h
  obtain ⟨q,hq,hd,ho,big,d3⟩ := HighElevenRoots.big_root ha ha0
  have qlarge : 3 < q := (by decide : 3 < 2^35).trans big
  have q2 : q ≠ 2 := ne_of_gt ((by decide : 2<3).trans qlarge)
  have q3 : q ≠ 3 := ne_of_gt qlarge
  obtain ⟨_,seed,_,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have hqp := seed q hq q2 (by simpa only [Finset.mem_singleton] using q3) hd
  have qn : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hqp).1)
  have qmod : q%3=2 := mod3_of_dvd_succ d3
  exact ⟨q,hq,qn,hd,seed_gt hP bal hq hd ho qmod,d3,ho⟩

#print axioms unitary_large_charged_seed
end HighElevenSeedBound
