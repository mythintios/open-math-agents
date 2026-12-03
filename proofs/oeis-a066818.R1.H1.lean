import OMAReductions.R_oeis_a066818_R1

/-! A finite certificate for the partial sums of Sophie Germain primes.
The index of each prime is certified by counting all qualifying smaller
numbers. The second table supplies an index for each input from 1 to 2000. -/
namespace A066818Certificate
open OMA.S_oeis_a066818

private def sumAt (k : ℕ) : ℕ := (#[0, 2, 5, 10, 21, 44, 73, 114, 167, 250, 339, 452, 583, 756, 935, 1126, 1359, 1598, 1849, 2130, 2423, 2782, 3201, 3632, 4075, 4566, 5075, 5668, 6309, 6962, 7621, 8304, 9023, 9766, 10527, 11336, 12247, 13200, 14213, 15232, 16263, 17312, 18415, 19638, 20867, 22156, 23565, 25004, 26455, 27936, 29435, 30946] : Array ℕ)[k]?.getD 0

private def term (i : ℕ) := sumAt (i+1) - sumAt i

private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => (p % (k+2) != 0) && trial p k

private theorem trial_spec (p k : ℕ) :
    trial p k = true ↔ ∀ d, 2 ≤ d → d ≤ k+1 → ¬ d ∣ p := by
  induction k with
  | zero => simp [trial]; omega
  | succ k ih =>
    simp only [trial, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨hl, hr⟩ d hd hdk
      by_cases h : d = k+2
      · simpa [h] using hl
      · exact hr d hd (by omega)
    · intro h
      exact ⟨h (k+2) (by omega) (by omega), fun d hd hdk => h d hd (by omega)⟩

private instance fastPrime (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff (2 ≤ p ∧ trial p (p.sqrt-1) = true) (by
    rw [Nat.prime_def_le_sqrt, trial_spec]
    constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, fun d hd hd' => h d hd ?_⟩ <;> omega)

private def primeCondition (p : ℕ) : Prop := p.Prime ∧ (2*p+1).Prime
private instance : DecidablePred primeCondition := fun p =>
  inferInstanceAs (Decidable (p.Prime ∧ (2*p+1).Prime))

private def TermCertificate (i : ℕ) : Prop :=
  sumAt i + term i = sumAt (i+1) ∧ primeCondition (term i) ∧
  Nat.count primeCondition (term i) = i

private instance (i : ℕ) : Decidable (TermCertificate i) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private theorem rank_0 : Nat.count primeCondition 2 = 0 := by
  decide
private theorem cert_0 : TermCertificate 0 := ⟨by decide, by decide +kernel, rank_0⟩

private theorem rank_1 : Nat.count primeCondition 3 = 1 := by
  change Nat.count primeCondition (2 + 1) = 1
  rw [Nat.count_add, rank_0]
  decide +kernel
private theorem cert_1 : TermCertificate 1 := ⟨by decide, by decide +kernel, rank_1⟩

private theorem rank_2 : Nat.count primeCondition 5 = 2 := by
  change Nat.count primeCondition (3 + 2) = 2
  rw [Nat.count_add, rank_1]
  decide +kernel
private theorem cert_2 : TermCertificate 2 := ⟨by decide, by decide +kernel, rank_2⟩

private theorem rank_3 : Nat.count primeCondition 11 = 3 := by
  change Nat.count primeCondition (5 + 6) = 3
  rw [Nat.count_add, rank_2]
  decide +kernel
private theorem cert_3 : TermCertificate 3 := ⟨by decide, by decide +kernel, rank_3⟩

private theorem rank_4 : Nat.count primeCondition 23 = 4 := by
  change Nat.count primeCondition (11 + 12) = 4
  rw [Nat.count_add, rank_3]
  decide +kernel
private theorem cert_4 : TermCertificate 4 := ⟨by decide, by decide +kernel, rank_4⟩

private theorem rank_5 : Nat.count primeCondition 29 = 5 := by
  change Nat.count primeCondition (23 + 6) = 5
  rw [Nat.count_add, rank_4]
  decide +kernel
private theorem cert_5 : TermCertificate 5 := ⟨by decide, by decide +kernel, rank_5⟩

private theorem rank_6 : Nat.count primeCondition 41 = 6 := by
  change Nat.count primeCondition (29 + 12) = 6
  rw [Nat.count_add, rank_5]
  decide +kernel
private theorem cert_6 : TermCertificate 6 := ⟨by decide, by decide +kernel, rank_6⟩

private theorem rank_7 : Nat.count primeCondition 53 = 7 := by
  change Nat.count primeCondition (41 + 12) = 7
  rw [Nat.count_add, rank_6]
  decide +kernel
private theorem cert_7 : TermCertificate 7 := ⟨by decide, by decide +kernel, rank_7⟩

private theorem rank_8 : Nat.count primeCondition 83 = 8 := by
  change Nat.count primeCondition (53 + 30) = 8
  rw [Nat.count_add, rank_7]
  decide +kernel
private theorem cert_8 : TermCertificate 8 := ⟨by decide, by decide +kernel, rank_8⟩

private theorem rank_9 : Nat.count primeCondition 89 = 9 := by
  change Nat.count primeCondition (83 + 6) = 9
  rw [Nat.count_add, rank_8]
  decide +kernel
private theorem cert_9 : TermCertificate 9 := ⟨by decide, by decide +kernel, rank_9⟩

private theorem rank_10 : Nat.count primeCondition 113 = 10 := by
  change Nat.count primeCondition (89 + 24) = 10
  rw [Nat.count_add, rank_9]
  decide +kernel
private theorem cert_10 : TermCertificate 10 := ⟨by decide, by decide +kernel, rank_10⟩

private theorem rank_11 : Nat.count primeCondition 131 = 11 := by
  change Nat.count primeCondition (113 + 18) = 11
  rw [Nat.count_add, rank_10]
  decide +kernel
private theorem cert_11 : TermCertificate 11 := ⟨by decide, by decide +kernel, rank_11⟩

private theorem rank_12 : Nat.count primeCondition 173 = 12 := by
  change Nat.count primeCondition (131 + 42) = 12
  rw [Nat.count_add, rank_11]
  decide +kernel
private theorem cert_12 : TermCertificate 12 := ⟨by decide, by decide +kernel, rank_12⟩

private theorem rank_13 : Nat.count primeCondition 179 = 13 := by
  change Nat.count primeCondition (173 + 6) = 13
  rw [Nat.count_add, rank_12]
  decide +kernel
private theorem cert_13 : TermCertificate 13 := ⟨by decide, by decide +kernel, rank_13⟩

private theorem rank_14 : Nat.count primeCondition 191 = 14 := by
  change Nat.count primeCondition (179 + 12) = 14
  rw [Nat.count_add, rank_13]
  decide +kernel
private theorem cert_14 : TermCertificate 14 := ⟨by decide, by decide +kernel, rank_14⟩

private theorem rank_15 : Nat.count primeCondition 233 = 15 := by
  change Nat.count primeCondition (191 + 42) = 15
  rw [Nat.count_add, rank_14]
  decide +kernel
private theorem cert_15 : TermCertificate 15 := ⟨by decide, by decide +kernel, rank_15⟩

private theorem rank_16 : Nat.count primeCondition 239 = 16 := by
  change Nat.count primeCondition (233 + 6) = 16
  rw [Nat.count_add, rank_15]
  decide +kernel
private theorem cert_16 : TermCertificate 16 := ⟨by decide, by decide +kernel, rank_16⟩

private theorem rank_17 : Nat.count primeCondition 251 = 17 := by
  change Nat.count primeCondition (239 + 12) = 17
  rw [Nat.count_add, rank_16]
  decide +kernel
private theorem cert_17 : TermCertificate 17 := ⟨by decide, by decide +kernel, rank_17⟩

private theorem rank_18 : Nat.count primeCondition 281 = 18 := by
  change Nat.count primeCondition (251 + 30) = 18
  rw [Nat.count_add, rank_17]
  decide +kernel
private theorem cert_18 : TermCertificate 18 := ⟨by decide, by decide +kernel, rank_18⟩

private theorem rank_19 : Nat.count primeCondition 293 = 19 := by
  change Nat.count primeCondition (281 + 12) = 19
  rw [Nat.count_add, rank_18]
  decide +kernel
private theorem cert_19 : TermCertificate 19 := ⟨by decide, by decide +kernel, rank_19⟩

private theorem rank_20 : Nat.count primeCondition 359 = 20 := by
  change Nat.count primeCondition (293 + 66) = 20
  rw [Nat.count_add, rank_19]
  decide +kernel
private theorem cert_20 : TermCertificate 20 := ⟨by decide, by decide +kernel, rank_20⟩

private theorem rank_21 : Nat.count primeCondition 419 = 21 := by
  change Nat.count primeCondition (359 + 60) = 21
  rw [Nat.count_add, rank_20]
  decide +kernel
private theorem cert_21 : TermCertificate 21 := ⟨by decide, by decide +kernel, rank_21⟩

private theorem rank_22 : Nat.count primeCondition 431 = 22 := by
  change Nat.count primeCondition (419 + 12) = 22
  rw [Nat.count_add, rank_21]
  decide +kernel
private theorem cert_22 : TermCertificate 22 := ⟨by decide, by decide +kernel, rank_22⟩

private theorem rank_23 : Nat.count primeCondition 443 = 23 := by
  change Nat.count primeCondition (431 + 12) = 23
  rw [Nat.count_add, rank_22]
  decide +kernel
private theorem cert_23 : TermCertificate 23 := ⟨by decide, by decide +kernel, rank_23⟩

private theorem rank_24 : Nat.count primeCondition 491 = 24 := by
  change Nat.count primeCondition (443 + 48) = 24
  rw [Nat.count_add, rank_23]
  decide +kernel
private theorem cert_24 : TermCertificate 24 := ⟨by decide, by decide +kernel, rank_24⟩

private theorem rank_25 : Nat.count primeCondition 509 = 25 := by
  change Nat.count primeCondition (491 + 18) = 25
  rw [Nat.count_add, rank_24]
  decide +kernel
private theorem cert_25 : TermCertificate 25 := ⟨by decide, by decide +kernel, rank_25⟩

private theorem rank_26 : Nat.count primeCondition 593 = 26 := by
  change Nat.count primeCondition (509 + 84) = 26
  rw [Nat.count_add, rank_25]
  decide +kernel
private theorem cert_26 : TermCertificate 26 := ⟨by decide, by decide +kernel, rank_26⟩

private theorem rank_27 : Nat.count primeCondition 641 = 27 := by
  change Nat.count primeCondition (593 + 48) = 27
  rw [Nat.count_add, rank_26]
  decide +kernel
private theorem cert_27 : TermCertificate 27 := ⟨by decide, by decide +kernel, rank_27⟩

private theorem rank_28 : Nat.count primeCondition 653 = 28 := by
  change Nat.count primeCondition (641 + 12) = 28
  rw [Nat.count_add, rank_27]
  decide +kernel
private theorem cert_28 : TermCertificate 28 := ⟨by decide, by decide +kernel, rank_28⟩

private theorem rank_29 : Nat.count primeCondition 659 = 29 := by
  change Nat.count primeCondition (653 + 6) = 29
  rw [Nat.count_add, rank_28]
  decide +kernel
private theorem cert_29 : TermCertificate 29 := ⟨by decide, by decide +kernel, rank_29⟩

private theorem rank_30 : Nat.count primeCondition 683 = 30 := by
  change Nat.count primeCondition (659 + 24) = 30
  rw [Nat.count_add, rank_29]
  decide +kernel
private theorem cert_30 : TermCertificate 30 := ⟨by decide, by decide +kernel, rank_30⟩

private theorem rank_31 : Nat.count primeCondition 719 = 31 := by
  change Nat.count primeCondition (683 + 36) = 31
  rw [Nat.count_add, rank_30]
  decide +kernel
private theorem cert_31 : TermCertificate 31 := ⟨by decide, by decide +kernel, rank_31⟩

private theorem rank_32 : Nat.count primeCondition 743 = 32 := by
  change Nat.count primeCondition (719 + 24) = 32
  rw [Nat.count_add, rank_31]
  decide +kernel
private theorem cert_32 : TermCertificate 32 := ⟨by decide, by decide +kernel, rank_32⟩

private theorem rank_33 : Nat.count primeCondition 761 = 33 := by
  change Nat.count primeCondition (743 + 18) = 33
  rw [Nat.count_add, rank_32]
  decide +kernel
private theorem cert_33 : TermCertificate 33 := ⟨by decide, by decide +kernel, rank_33⟩

private theorem rank_34 : Nat.count primeCondition 809 = 34 := by
  change Nat.count primeCondition (761 + 48) = 34
  rw [Nat.count_add, rank_33]
  decide +kernel
private theorem cert_34 : TermCertificate 34 := ⟨by decide, by decide +kernel, rank_34⟩

private theorem rank_35 : Nat.count primeCondition 911 = 35 := by
  change Nat.count primeCondition (809 + 102) = 35
  rw [Nat.count_add, rank_34]
  decide +kernel
private theorem cert_35 : TermCertificate 35 := ⟨by decide, by decide +kernel, rank_35⟩

private theorem rank_36 : Nat.count primeCondition 953 = 36 := by
  change Nat.count primeCondition (911 + 42) = 36
  rw [Nat.count_add, rank_35]
  decide +kernel
private theorem cert_36 : TermCertificate 36 := ⟨by decide, by decide +kernel, rank_36⟩

private theorem rank_37 : Nat.count primeCondition 1013 = 37 := by
  change Nat.count primeCondition (953 + 60) = 37
  rw [Nat.count_add, rank_36]
  decide +kernel
private theorem cert_37 : TermCertificate 37 := ⟨by decide, by decide +kernel, rank_37⟩

private theorem rank_38 : Nat.count primeCondition 1019 = 38 := by
  change Nat.count primeCondition (1013 + 6) = 38
  rw [Nat.count_add, rank_37]
  decide +kernel
private theorem cert_38 : TermCertificate 38 := ⟨by decide, by decide +kernel, rank_38⟩

private theorem rank_39 : Nat.count primeCondition 1031 = 39 := by
  change Nat.count primeCondition (1019 + 12) = 39
  rw [Nat.count_add, rank_38]
  decide +kernel
private theorem cert_39 : TermCertificate 39 := ⟨by decide, by decide +kernel, rank_39⟩

private theorem rank_40 : Nat.count primeCondition 1049 = 40 := by
  change Nat.count primeCondition (1031 + 18) = 40
  rw [Nat.count_add, rank_39]
  decide +kernel
private theorem cert_40 : TermCertificate 40 := ⟨by decide, by decide +kernel, rank_40⟩

private theorem rank_41 : Nat.count primeCondition 1103 = 41 := by
  change Nat.count primeCondition (1049 + 54) = 41
  rw [Nat.count_add, rank_40]
  decide +kernel
private theorem cert_41 : TermCertificate 41 := ⟨by decide, by decide +kernel, rank_41⟩

private theorem rank_42 : Nat.count primeCondition 1223 = 42 := by
  change Nat.count primeCondition (1103 + 120) = 42
  rw [Nat.count_add, rank_41]
  decide +kernel
private theorem cert_42 : TermCertificate 42 := ⟨by decide, by decide +kernel, rank_42⟩

private theorem rank_43 : Nat.count primeCondition 1229 = 43 := by
  change Nat.count primeCondition (1223 + 6) = 43
  rw [Nat.count_add, rank_42]
  decide +kernel
private theorem cert_43 : TermCertificate 43 := ⟨by decide, by decide +kernel, rank_43⟩

private theorem rank_44 : Nat.count primeCondition 1289 = 44 := by
  change Nat.count primeCondition (1229 + 60) = 44
  rw [Nat.count_add, rank_43]
  decide +kernel
private theorem cert_44 : TermCertificate 44 := ⟨by decide, by decide +kernel, rank_44⟩

private theorem rank_45 : Nat.count primeCondition 1409 = 45 := by
  change Nat.count primeCondition (1289 + 120) = 45
  rw [Nat.count_add, rank_44]
  decide +kernel
private theorem cert_45 : TermCertificate 45 := ⟨by decide, by decide +kernel, rank_45⟩

private theorem rank_46 : Nat.count primeCondition 1439 = 46 := by
  change Nat.count primeCondition (1409 + 30) = 46
  rw [Nat.count_add, rank_45]
  decide +kernel
private theorem cert_46 : TermCertificate 46 := ⟨by decide, by decide +kernel, rank_46⟩

private theorem rank_47 : Nat.count primeCondition 1451 = 47 := by
  change Nat.count primeCondition (1439 + 12) = 47
  rw [Nat.count_add, rank_46]
  decide +kernel
private theorem cert_47 : TermCertificate 47 := ⟨by decide, by decide +kernel, rank_47⟩

private theorem rank_48 : Nat.count primeCondition 1481 = 48 := by
  change Nat.count primeCondition (1451 + 30) = 48
  rw [Nat.count_add, rank_47]
  decide +kernel
private theorem cert_48 : TermCertificate 48 := ⟨by decide, by decide +kernel, rank_48⟩

private theorem rank_49 : Nat.count primeCondition 1499 = 49 := by
  change Nat.count primeCondition (1481 + 18) = 49
  rw [Nat.count_add, rank_48]
  decide +kernel
private theorem cert_49 : TermCertificate 49 := ⟨by decide, by decide +kernel, rank_49⟩

private theorem rank_50 : Nat.count primeCondition 1511 = 50 := by
  change Nat.count primeCondition (1499 + 12) = 50
  rw [Nat.count_add, rank_49]
  decide +kernel
private theorem cert_50 : TermCertificate 50 := ⟨by decide, by decide +kernel, rank_50⟩

private theorem terms_correct (i : Fin 51) : TermCertificate i.val := by
  fin_cases i
  · exact cert_0
  · exact cert_1
  · exact cert_2
  · exact cert_3
  · exact cert_4
  · exact cert_5
  · exact cert_6
  · exact cert_7
  · exact cert_8
  · exact cert_9
  · exact cert_10
  · exact cert_11
  · exact cert_12
  · exact cert_13
  · exact cert_14
  · exact cert_15
  · exact cert_16
  · exact cert_17
  · exact cert_18
  · exact cert_19
  · exact cert_20
  · exact cert_21
  · exact cert_22
  · exact cert_23
  · exact cert_24
  · exact cert_25
  · exact cert_26
  · exact cert_27
  · exact cert_28
  · exact cert_29
  · exact cert_30
  · exact cert_31
  · exact cert_32
  · exact cert_33
  · exact cert_34
  · exact cert_35
  · exact cert_36
  · exact cert_37
  · exact cert_38
  · exact cert_39
  · exact cert_40
  · exact cert_41
  · exact cert_42
  · exact cert_43
  · exact cert_44
  · exact cert_45
  · exact cert_46
  · exact cert_47
  · exact cert_48
  · exact cert_49
  · exact cert_50

private theorem sumAt_correct (k : ℕ) (hk : k ≤ 51) :
    ∑ i ∈ Finset.range k, sg i = sumAt k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := terms_correct ⟨k, by omega⟩
    obtain ⟨hp, ht, hc⟩ := h
    have hsg : sg k = term k := by
      change Nat.nth primeCondition k = term k
      change Nat.count primeCondition (term k) = k at hc
      conv_lhs => rw [← hc]
      exact Nat.nth_count (p := primeCondition) ht
    rw [Finset.sum_range_succ, ih (by omega), hsg]
    exact hp

private def witness (b j : ℕ) : ℕ :=
  let rows : Array (Array ℕ) := #[
    #[1, 2, 1, 12, 1, 2, 3, 2, 1, 4, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 4],
    #[1, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 10, 1, 8, 3, 2, 15, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 4, 1, 4, 11, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6],
    #[1, 2, 3, 2, 1, 4, 1, 2, 7, 4, 1, 16, 5, 8, 7, 4, 3, 4, 5, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4, 13, 2, 9, 2, 1, 4, 1, 6, 3, 8, 3, 4, 7, 2, 21, 2, 1, 10, 1, 6],
    #[9, 2, 3, 6, 1, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 4, 1, 4, 13, 2, 15, 2, 1, 4, 1, 8, 3, 8, 3, 6, 5, 2, 3, 2, 1, 4, 1, 2, 7, 2, 1, 6, 1, 6, 7, 8],
    #[3, 4, 7, 6, 43, 2, 5, 4, 1, 6, 9, 4, 3, 12, 13, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 12, 1, 2, 3, 4, 1, 10, 5, 2, 7, 2, 1, 6, 1, 6, 3, 4, 33, 6, 7, 2, 3, 4, 1, 4],
    #[19, 2, 3, 8, 1, 4, 11, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 10, 1, 12, 3, 2, 3, 6, 1, 2, 13, 2, 1, 6, 1, 8, 3, 20, 21, 4, 5, 2, 43, 4, 1, 4, 5, 6, 7, 4, 3, 12, 11, 6],
    #[3, 2, 3, 10, 1, 2, 3, 2, 1, 4, 1, 2, 9, 10, 1, 4, 7, 20, 7, 8, 3, 10, 5, 6, 7, 2, 3, 4, 1, 18, 13, 2, 15, 10, 1, 6, 3, 4, 3, 16, 13, 2, 3, 2, 1, 4, 1, 2, 3, 16],
    #[1, 4, 5, 2, 15, 8, 1, 4, 11, 6, 13, 2, 3, 12, 1, 6, 9, 2, 3, 6, 1, 14, 3, 2, 5, 4, 1, 2, 3, 4, 1, 16, 35, 2, 7, 14, 1, 4, 5, 6, 3, 2, 9, 6, 1, 2, 9, 4, 1, 4],
    #[11, 8, 9, 2, 5, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 8, 3, 4, 3, 16, 11, 2, 7, 2, 1, 6, 1, 8, 3, 2, 5, 4, 1, 2, 3, 4, 1, 4, 5, 2, 13, 4, 1, 6, 7, 6],
    #[3, 2, 3, 28, 1, 2, 3, 2, 1, 18, 1, 2, 7, 8, 1, 4, 11, 6, 3, 4, 15, 10, 7, 2, 13, 8, 1, 4, 5, 8, 3, 2, 9, 6, 1, 2, 7, 4, 1, 6, 17, 8, 3, 2, 11, 6, 1, 2, 3, 4],
    #[1, 4, 5, 2, 7, 8, 1, 12, 37, 8, 3, 14, 3, 6, 11, 2, 7, 2, 1, 4, 1, 18, 9, 8, 5, 4, 5, 6, 7, 16, 3, 18, 5, 6, 13, 2, 3, 10, 1, 6, 13, 2, 5, 6, 1, 6, 3, 4, 5, 4],
    #[13, 2, 3, 14, 1, 4, 5, 2, 3, 8, 1, 18, 5, 2, 13, 2, 1, 6, 1, 6, 9, 2, 5, 6, 1, 8, 3, 4, 9, 4, 11, 2, 3, 8, 1, 4, 5, 2, 3, 8, 1, 4, 43, 2, 7, 2, 1, 4, 1, 6],
    #[19, 2, 3, 6, 1, 8, 3, 2, 3, 4, 1, 2, 7, 2, 1, 24, 1, 6, 7, 4, 3, 4, 17, 14, 7, 2, 9, 6, 1, 8, 3, 4, 3, 12, 11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 6, 5, 2, 3, 22],
    #[1, 4, 13, 2, 7, 2, 1, 10, 1, 6, 9, 4, 3, 36, 5, 6, 3, 2, 9, 4, 1, 2, 3, 10, 1, 12, 11, 2, 9, 4, 1, 10, 5, 6, 15, 2, 9, 4, 1, 8, 3, 8, 27, 10, 5, 2, 7, 4, 1, 6],
    #[11, 14, 9, 2, 15, 4, 1, 12, 3, 8, 11, 4, 5, 2, 7, 8, 1, 4, 11, 8, 9, 2, 3, 6, 1, 24, 9, 2, 3, 4, 1, 14, 3, 2, 11, 4, 1, 2, 7, 4, 1, 18, 5, 8, 7, 2, 3, 4, 1, 6],
    #[3, 2, 5, 6, 1, 2, 19, 10, 1, 18, 11, 8, 3, 2, 5, 4, 1, 2, 7, 8, 1, 16, 7, 8, 13, 4, 3, 10, 5, 6, 9, 2, 5, 6, 1, 6, 3, 4, 9, 4, 17, 2, 7, 16, 1, 24, 7, 12, 3, 4],
    #[3, 4, 13, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 12, 1, 18, 3, 8, 11, 4, 5, 2, 21, 4, 1, 4, 5, 12, 9, 4, 3, 12, 11, 6, 3, 2, 3, 12],
    #[1, 2, 3, 2, 1, 4, 1, 2, 9, 4, 1, 4, 5, 6, 13, 4, 3, 6, 7, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 6, 1, 2, 7, 8, 1, 4, 23, 12, 19, 4, 15, 10, 5, 6, 7, 8, 3, 4, 7, 12],
    #[3, 2, 5, 6, 1, 2, 7, 4, 1, 6, 13, 14, 9, 2, 11, 4, 1, 6, 3, 4, 9, 16, 5, 2, 7, 4, 1, 12, 11, 8, 3, 2, 5, 16, 1, 2, 3, 10, 1, 6, 13, 2, 3, 10, 1, 4, 5, 2, 7, 4],
    #[1, 10, 5, 14, 7, 4, 3, 6, 17, 6, 3, 2, 9, 10, 1, 2, 3, 10, 1, 4, 11, 2, 3, 16, 1, 4, 5, 2, 7, 10, 1, 10, 7, 8, 13, 2, 3, 4, 1, 6, 13, 2, 17, 18, 1, 6, 13, 4, 3, 4],
    #[11, 18, 3, 2, 5, 24, 1, 2, 3, 4, 1, 4, 47, 2, 7, 2, 1, 4, 1, 6, 3, 10, 3, 6, 5, 2, 9, 2, 1, 4, 1, 24, 9, 2, 11, 6, 1, 12, 3, 4, 3, 4, 5, 2, 13, 2, 1, 4, 1, 6],
    #[3, 14, 3, 12, 13, 2, 7, 2, 1, 10, 1, 8, 51, 2, 5, 4, 1, 14, 9, 4, 9, 4, 5, 12, 13, 4, 3, 6, 5, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 6, 1, 2, 3, 10, 1, 4, 11, 2, 3, 10],
    #[1, 4, 7, 2, 13, 20, 1, 4, 5, 8, 9, 2, 3, 6, 1, 8, 7, 2, 3, 6, 1, 8, 7, 2, 15, 12, 1, 6, 19, 4, 9, 4, 13, 8, 7, 8, 5, 12, 29, 6, 3, 4, 3, 6, 7, 2, 15, 2, 1, 4],
    #[1, 8, 3, 8, 11, 6, 5, 2, 9, 4, 1, 16, 7, 6, 7, 2, 11, 28, 1, 12, 3, 4, 5, 18, 7, 2, 3, 14, 1, 4, 23, 2, 3, 10, 1, 6, 5, 2, 7, 16, 1, 4, 5, 8, 13, 2, 9, 16, 1, 8],
    #[9, 4, 3, 6, 5, 6, 3, 2, 9, 4, 1, 2, 3, 8, 1, 4, 11, 2, 3, 10, 1, 22, 13, 2, 15, 2, 1, 4, 1, 6, 9, 2, 5, 6, 1, 20, 9, 4, 3, 10, 11, 8, 9, 2, 5, 6, 1, 6, 3, 16],
    #[15, 28, 5, 2, 13, 4, 1, 4, 5, 8, 9, 4, 5, 12, 35, 8, 3, 4, 3, 4, 11, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 5, 2, 7, 2, 1, 6, 1, 12, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4],
    #[1, 2, 9, 8, 1, 4, 11, 6, 3, 20, 3, 16, 7, 2, 7, 2, 1, 10, 1, 8, 9, 2, 5, 10, 1, 6, 13, 10, 5, 10, 11, 8, 7, 14, 11, 6, 5, 14, 7, 4, 15, 18, 13, 8, 7, 4, 9, 12, 11, 6],
    #[3, 4, 33, 6, 5, 2, 3, 10, 1, 4, 19, 2, 3, 8, 1, 6, 7, 2, 7, 10, 1, 16, 7, 6, 7, 2, 9, 4, 1, 6, 13, 8, 5, 10, 5, 6, 9, 4, 3, 12, 23, 8, 31, 2, 5, 12, 1, 6, 3, 8],
    #[17, 4, 5, 2, 13, 4, 1, 4, 5, 6, 19, 4, 3, 6, 5, 6, 3, 2, 3, 6, 1, 2, 3, 2, 1, 4, 1, 2, 3, 4, 1, 4, 37, 2, 7, 14, 1, 4, 5, 8, 3, 2, 3, 10, 1, 2, 9, 2, 1, 4],
    #[1, 8, 7, 2, 5, 12, 1, 6, 9, 4, 3, 4, 17, 14, 7, 2, 5, 4, 1, 6, 3, 4, 3, 16, 23, 2, 3, 2, 1, 6, 1, 2, 3, 2, 1, 6, 1, 2, 3, 4, 1, 10, 7, 2, 7, 8, 1, 6, 5, 8],
    #[3, 4, 9, 12, 5, 2, 7, 10, 1, 4, 13, 14, 3, 28, 5, 12, 13, 2, 27, 16, 1, 4, 5, 6, 13, 2, 5, 4, 1, 8, 13, 4, 3, 6, 5, 6, 9, 2, 3, 6, 1, 8, 3, 2, 11, 4, 1, 2, 3, 4],
    #[1, 30, 5, 2, 7, 8, 1, 4, 11, 12, 3, 2, 5, 6, 1, 2, 15, 10, 1, 12, 17, 24, 3, 2, 5, 4, 1, 2, 7, 4, 1, 22, 5, 6, 7, 4, 3, 4, 17, 6, 3, 2, 5, 6, 1, 2, 3, 4, 1, 4],
    #[11, 2, 3, 2, 1, 4, 1, 2, 3, 8, 1, 10, 5, 2, 13, 2, 1, 18, 1, 6, 9, 2, 5, 6, 1, 6, 3, 20, 9, 12, 11, 2, 7, 8, 1, 4, 11, 12, 7, 10, 15, 4, 13, 8, 7, 4, 3, 4, 5, 6],
    #[9, 2, 3, 10, 1, 8, 3, 2, 3, 6, 1, 2, 7, 2, 1, 24, 1, 6, 7, 20, 15, 4, 7, 6, 7, 4, 5, 4, 5, 6, 9, 14, 3, 12, 11, 6, 3, 2, 3, 10, 1, 2, 15, 2, 1, 40, 1, 12, 3, 4],
    #[9, 4, 5, 2, 25, 8, 1, 16, 5, 6, 3, 4, 3, 6, 5, 2, 7, 2, 1, 4, 1, 8, 3, 10, 15, 4, 11, 2, 9, 10, 1, 4, 5, 8, 15, 2, 3, 4, 1, 8, 21, 2, 3, 10, 1, 8, 7, 2, 3, 6],
    #[1, 14, 7, 2, 11, 4, 1, 6, 7, 10, 9, 4, 7, 8, 7, 4, 3, 4, 11, 30, 15, 2, 3, 6, 1, 14, 3, 2, 3, 4, 1, 2, 13, 2, 1, 22, 1, 6, 9, 4, 3, 10, 7, 6, 13, 2, 39, 6, 1, 6],
    #[3, 4, 5, 6, 23, 2, 25, 16, 1, 4, 23, 8, 3, 10, 11, 6, 5, 2, 7, 8, 1, 10, 5, 18, 45, 2, 5, 6, 1, 8, 9, 8, 5, 6, 5, 8, 3, 20, 9, 4, 11, 2, 15, 8, 1, 4, 23, 18, 9, 4],
    #[3, 4, 13, 12, 21, 2, 3, 4, 1, 6, 3, 2, 3, 10, 1, 2, 3, 2, 1, 16, 1, 2, 7, 2, 1, 6, 1, 6, 3, 4, 9, 10, 7, 2, 7, 4, 1, 46, 5, 12, 3, 4, 9, 12, 11, 2, 3, 10, 1, 6],
    #[13, 2, 3, 10, 1, 6, 5, 2, 21, 4, 1, 4, 7, 6, 7, 8, 47, 18, 11, 6, 3, 8, 3, 6, 7, 2, 13, 2, 1, 4, 1, 8, 13, 10, 5, 24, 11, 6, 3, 16, 3, 10, 5, 2, 49, 2, 1, 10, 1, 20],
    #[13, 4, 5, 6, 5, 6, 9, 4, 5, 12, 17, 8, 3, 8, 11, 4, 5, 2, 3, 8, 1, 4, 5, 2, 7, 4, 1, 4, 29, 6, 19, 2, 3, 16, 1, 8, 3, 2, 3, 4, 1, 2, 3, 2, 1, 4, 1, 2, 7, 10]]
  ((rows[b]?.getD #[])[j]?).getD 0

private def Row (b : ℕ) : Prop :=
  ∀ j : Fin 50, let k := witness b j.val
    0 < k ∧ k ≤ 51 ∧ (1+50*b+j.val+sumAt k).Prime

private instance (b : ℕ) : Decidable (Row b) := by
  unfold Row
  infer_instance

private theorem row_0 : Row 0 := by decide +kernel
private theorem row_1 : Row 1 := by decide +kernel
private theorem row_2 : Row 2 := by decide +kernel
private theorem row_3 : Row 3 := by decide +kernel
private theorem row_4 : Row 4 := by decide +kernel
private theorem row_5 : Row 5 := by decide +kernel
private theorem row_6 : Row 6 := by decide +kernel
private theorem row_7 : Row 7 := by decide +kernel
private theorem row_8 : Row 8 := by decide +kernel
private theorem row_9 : Row 9 := by decide +kernel
private theorem row_10 : Row 10 := by decide +kernel
private theorem row_11 : Row 11 := by decide +kernel
private theorem row_12 : Row 12 := by decide +kernel
private theorem row_13 : Row 13 := by decide +kernel
private theorem row_14 : Row 14 := by decide +kernel
private theorem row_15 : Row 15 := by decide +kernel
private theorem row_16 : Row 16 := by decide +kernel
private theorem row_17 : Row 17 := by decide +kernel
private theorem row_18 : Row 18 := by decide +kernel
private theorem row_19 : Row 19 := by decide +kernel
private theorem row_20 : Row 20 := by decide +kernel
private theorem row_21 : Row 21 := by decide +kernel
private theorem row_22 : Row 22 := by decide +kernel
private theorem row_23 : Row 23 := by decide +kernel
private theorem row_24 : Row 24 := by decide +kernel
private theorem row_25 : Row 25 := by decide +kernel
private theorem row_26 : Row 26 := by decide +kernel
private theorem row_27 : Row 27 := by decide +kernel
private theorem row_28 : Row 28 := by decide +kernel
private theorem row_29 : Row 29 := by decide +kernel
private theorem row_30 : Row 30 := by decide +kernel
private theorem row_31 : Row 31 := by decide +kernel
private theorem row_32 : Row 32 := by decide +kernel
private theorem row_33 : Row 33 := by decide +kernel
private theorem row_34 : Row 34 := by decide +kernel
private theorem row_35 : Row 35 := by decide +kernel
private theorem row_36 : Row 36 := by decide +kernel
private theorem row_37 : Row 37 := by decide +kernel
private theorem row_38 : Row 38 := by decide +kernel
private theorem row_39 : Row 39 := by decide +kernel

private theorem rows_correct (b : Fin 40) : Row b.val := by
  fin_cases b
  · exact row_0
  · exact row_1
  · exact row_2
  · exact row_3
  · exact row_4
  · exact row_5
  · exact row_6
  · exact row_7
  · exact row_8
  · exact row_9
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22
  · exact row_23
  · exact row_24
  · exact row_25
  · exact row_26
  · exact row_27
  · exact row_28
  · exact row_29
  · exact row_30
  · exact row_31
  · exact row_32
  · exact row_33
  · exact row_34
  · exact row_35
  · exact row_36
  · exact row_37
  · exact row_38
  · exact row_39

theorem finite_range (n : ℕ) (hn : 0 < n) (hmax : n ≤ 2000) :
    ∃ k : ℕ, 0 < k ∧ (n + ∑ i ∈ Finset.range k, sg i).Prime := by
  let b : Fin 40 := ⟨(n-1)/50, by omega⟩
  let j : Fin 50 := ⟨(n-1)%50, Nat.mod_lt _ (by decide)⟩
  obtain ⟨hpos, hbound, hprime⟩ := rows_correct b j
  refine ⟨witness b.val j.val, hpos, ?_⟩
  rw [sumAt_correct _ hbound]
  have hn' : 1+50*b.val+j.val = n := by dsimp [b,j]; omega
  rwa [hn'] at hprime

end A066818Certificate

theorem OMA.solution : OMA.R_oeis_a066818_R1.H1 := A066818Certificate.finite_range
