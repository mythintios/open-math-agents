import OMAReductions.R_oeis_a089348_R1

namespace A089348Finite
open OMA.S_oeis_a089348

private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | j+2 => decide (p % (j+2) ≠ 0) && trial p (j+1)

private theorem trial_sound {p u : ℕ} (h : trial p u = true) :
    ∀ j, 2 ≤ j → j ≤ u → ¬ j ∣ p := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro j hj hu
    rcases u with _|_|u
    · omega
    · omega
    · simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at h
      by_cases eq : j = u+2
      · subst j; exact fun hdiv => h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (u+1) (by omega) h.2 j hj (by omega)

private def verifiedPrime (p : ℕ) : Bool := decide (2 ≤ p) && trial p p.sqrt

private theorem verifiedPrime_sound {p : ℕ} (h : verifiedPrime p = true) : p.Prime := by
  simp only [verifiedPrime,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1,trial_sound h.2⟩

private def certificate (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: ks => (decide (0 < k ∧ k < n) && verifiedPrime (10*k*n+1)) && certificate (n+1) ks

private theorem sound (ks : List ℕ) (n : ℕ) (h : certificate n ks = true)
    {x : ℕ} (lo : n ≤ x) (hi : x < n+ks.length) : a x < 10*x^2+1 := by
  induction ks generalizing n with
  | nil => simp at hi; omega
  | cons k ks ih =>
    simp only [certificate, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases e : x=n
    · subst x
      have mem : 10*k*n+1 ∈ {p : ℕ | Nat.Prime p ∧ ∃ j : ℕ, 0<j ∧ p=10*j*n+1} :=
        ⟨verifiedPrime_sound h.1.2,k,h.1.1.1,rfl⟩
      have low : a n ≤ 10*k*n+1 := Nat.sInf_le mem
      have lt := Nat.mul_lt_mul_of_pos_right h.1.1.2 (show 0<n by omega)
      nlinarith
    · apply ih (n+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

set_option maxRecDepth 8192 in
private theorem block0 {x : ℕ} (lo : 3 ≤ x) (hi : x < 35) :
    a x < 10*x^2+1 := sound [1,1,2,1,1,3,2,1,3,2,1,2,1,4,6,1,1,2,1,3,2,1,1,2,1,1,5,2,1,2,1,3] 3 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block1 {x : ℕ} (lo : 35 ≤ x) (hi : x < 67) :
    a x < 10*x^2+1 := sound [2,5,4,2,3,1,2,1,1,2,4,1,2,7,1,6,2,1,2,1,6,5,1,3,2,1,3,3,1,1,2,1] 35 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block2 {x : ℕ} (lo : 67 ≤ x) (hi : x < 99) :
    a x < 10*x^2+1 := sound [3,2,1,1,3,3,9,2,1,1,3,3,3,2,1,1,14,3,3,2,2,1,3,2,1,6,2,1,2,5,1,6] 67 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block3 {x : ℕ} (lo : 99 ≤ x) (hi : x < 131) :
    a x < 10*x^2+1 := sound [1,3,5,1,1,2,1,1,2,2,1,3,2,3,3,2,1,5,1,1,2,1,3,2,1,7,9,2,4,6,1,1] 99 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block4 {x : ℕ} (lo : 131 ≤ x) (hi : x < 163) :
    a x < 10*x^2+1 := sound [2,1,7,3,3,1,2,1,9,2,3,3,2,6,1,6,1,1,5,2,1,2,1,3,3,2,1,5,2,1,2,1] 131 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block5 {x : ℕ} (lo : 163 ≤ x) (hi : x < 195) :
    a x < 10*x^2+1 := sound [4,8,2,7,3,2,4,3,4,1,2,1,4,3,2,4,2,1,1,8,1,3,2,1,1,2,4,1,2,4,1,2] 163 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block6 {x : ℕ} (lo : 195 ≤ x) (hi : x < 227) :
    a x < 10*x^2+1 := sound [1,3,5,5,6,2,1,4,3,3,3,5,3,1,3,2,1,2,1,1,3,1,4,11,3,7,2,1,3,2,1,3] 195 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block7 {x : ℕ} (lo : 227 ≤ x) (hi : x < 259) :
    a x < 10*x^2+1 := sound [5,1,3,8,1,3,3,1,1,2,1,1,6,2,1,5,2,1,3,5,3,5,5,9,2,1,1,2,1,3,9,3] 227 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block8 {x : ℕ} (lo : 259 ≤ x) (hi : x < 291) :
    a x < 10*x^2+1 := sound [1,5,6,1,2,2,3,15,1,9,2,3,1,2,1,1,2,2,3,5,1,1,3,2,4,3,1,1,2,3,6,2] 259 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block9 {x : ℕ} (lo : 291 ≤ x) (hi : x < 323) :
    a x < 10*x^2+1 := sound [2,3,2,2,4,6,1,3,2,1,1,5,3,1,2,1,4,3,5,4,2,1,3,3,2,4,3,1,1,3,2,1] 291 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block10 {x : ℕ} (lo : 323 ≤ x) (hi : x < 355) :
    a x < 10*x^2+1 := sound [6,2,1,2,1,4,2,1,3,8,1,15,2,1,1,2,1,7,8,2,4,3,7,1,5,2,1,2,1,4,9,1] 323 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block11 {x : ℕ} (lo : 355 ≤ x) (hi : x < 387) :
    a x < 10*x^2+1 := sound [3,2,1,1,3,4,3,3,1,4,5,2,1,5,1,1,3,3,6,2,3,1,2,2,4,5,2,1,3,2,1,5] 355 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block12 {x : ℕ} (lo : 387 ≤ x) (hi : x < 419) :
    a x < 10*x^2+1 := sound [2,1,8,3,1,2,1,3,2,5,4,3,3,1,5,1,6,2,1,9,3,2,1,3,1,4,3,3,3,9,3,3] 387 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block13 {x : ℕ} (lo : 419 ≤ x) (hi : x < 451) :
    a x < 10*x^2+1 := sound [8,1,1,5,1,1,2,1,1,3,2,6,9,2,4,2,4,6,2,2,1,8,2,1,2,1,1,3,2,1,11,2] 419 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block14 {x : ℕ} (lo : 451 ≤ x) (hi : x < 483) :
    a x < 10*x^2+1 := sound [4,2,3,6,5,1,3,2,1,4,2,1,4,2,1,6,2,6,1,6,2,1,2,3,1,2,4,3,8,1,3,3] 451 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block15 {x : ℕ} (lo : 483 ≤ x) (hi : x < 515) :
    a x < 10*x^2+1 := sound [1,13,3,1,1,8,2,6,3,4,1,3,1,4,2,6,4,11,1,1,2,3,1,5,2,1,2,1,3,3,3,6] 483 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block16 {x : ℕ} (lo : 515 ≤ x) (hi : x < 547) :
    a x < 10*x^2+1 := sound [2,2,1,3,5,3,8,3,1,9,2,1,9,1,6,2,7,9,3,5,1,5,3,1,2,4,3,9,1,1,11,3] 515 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block17 {x : ℕ} (lo : 547 ≤ x) (hi : x < 579) :
    a x < 10*x^2+1 := sound [1,12,4,1,5,1,1,5,3,7,5,1,1,5,3,4,2,1,1,2,3,3,6,1,1,9,3,1,5,4,4,3] 547 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block18 {x : ℕ} (lo : 579 ≤ x) (hi : x < 611) :
    a x < 10*x^2+1 := sound [1,1,2,1,3,2,1,1,6,1,4,2,2,3,3,4,3,3,2,1,2,4,1,2,4,3,2,3,3,2,1,1] 579 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block19 {x : ℕ} (lo : 611 ≤ x) (hi : x < 643) :
    a x < 10*x^2+1 := sound [11,1,1,2,1,3,5,3,7,2,1,1,3,6,6,6,1,4,8,1,1,2,4,7,3,1,9,3,2,4,2,1] 611 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block20 {x : ℕ} (lo : 643 ≤ x) (hi : x < 675) :
    a x < 10*x^2+1 := sound [10,8,1,3,2,1,1,2,3,1,6,4,1,2,1,1,6,3,7,2,3,4,6,1,3,8,1,1,2,2,4,9] 643 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block21 {x : ℕ} (lo : 675 ≤ x) (hi : x < 707) :
    a x < 10*x^2+1 := sound [5,1,5,1,1,6,3,4,9,1,3,2,1,3,2,5,1,2,5,6,2,1,1,11,1,1,3,3,6,2,4,9] 675 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block22 {x : ℕ} (lo : 707 ≤ x) (hi : x < 739) :
    a x < 10*x^2+1 := sound [3,5,10,9,2,1,3,2,1,2,2,7,5,2,1,3,2,4,3,7,7,2,3,4,2,1,1,6,1,7,2,5] 707 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block23 {x : ℕ} (lo : 739 ≤ x) (hi : x < 771) :
    a x < 10*x^2+1 := sound [3,9,1,7,3,4,1,3,4,1,8,3,3,6,2,1,2,1,12,2,1,7,9,1,7,3,7,12,3,1,1,2] 739 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block24 {x : ℕ} (lo : 771 ≤ x) (hi : x < 803) :
    a x < 10*x^2+1 := sound [3,4,2,1,3,8,2,4,2,2,3,2,2,1,5,3,4,2,3,1,5,3,4,2,1,7,3,5,3,2,1,3] 771 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block25 {x : ℕ} (lo : 803 ≤ x) (hi : x < 835) :
    a x < 10*x^2+1 := sound [2,3,3,3,2,1,6,1,1,12,3,3,2,1,1,2,1,4,2,1,1,2,7,3,5,2,1,6,1,6,2,8] 803 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block26 {x : ℕ} (lo : 835 ≤ x) (hi : x < 867) :
    a x < 10*x^2+1 := sound [6,5,2,4,3,4,4,3,1,3,2,1,3,11,2,1,2,1,9,3,5,6,6,1,3,3,5,6,5,1,3,2] 835 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block27 {x : ℕ} (lo : 867 ≤ x) (hi : x < 899) :
    a x < 10*x^2+1 := sound [2,1,5,2,4,3,1,1,3,1,4,8,2,4,3,1,1,2,4,1,5,2,12,3,3,15,5,1,1,2,1,6] 867 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block28 {x : ℕ} (lo : 899 ≤ x) (hi : x < 931) :
    a x < 10*x^2+1 := sound [2,1,1,2,2,1,11,2,3,3,1,6,12,3,9,8,1,1,2,1,4,2,3,1,2,1,3,2,2,1,5,3] 899 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block29 {x : ℕ} (lo : 931 ≤ x) (hi : x < 963) :
    a x < 10*x^2+1 := sound [1,3,2,1,2,3,1,5,1,3,5,1,1,8,3,1,3,7,1,2,1,1,3,2,1,2,2,4,2,1,7,8] 931 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block30 {x : ℕ} (lo : 963 ≤ x) (hi : x < 995) :
    a x < 10*x^2+1 := sound [1,3,2,1,12,9,2,3,2,1,3,3,2,4,2,1,1,3,1,6,2,2,1,3,1,3,3,1,7,2,1,1] 963 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block31 {x : ℕ} (lo : 995 ≤ x) (hi : x < 1027) :
    a x < 10*x^2+1 := sound [3,3,15,2,7,7,2,5,3,11,2,1,3,2,1,2,1,7,2,1,1,6,2,1,5,4,1,2,5,4,9,2] 995 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block32 {x : ℕ} (lo : 1027 ≤ x) (hi : x < 1059) :
    a x < 10*x^2+1 := sound [1,3,3,1,3,1,1,2,3,3,20,4,1,6,3,4,6,3,4,2,7,7,2,1,3,12,1,6,2,2,4,3] 1027 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block33 {x : ℕ} (lo : 1059 ≤ x) (hi : x < 1091) :
    a x < 10*x^2+1 := sound [3,1,2,5,1,5,1,3,2,5,1,2,1,7,3,2,3,2,1,1,3,2,18,5,1,9,2,1,3,5,1,9] 1059 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block34 {x : ℕ} (lo : 1091 ≤ x) (hi : x < 1123) :
    a x < 10*x^2+1 := sound [2,2,4,2,4,6,3,2,3,5,4,7,3,5,3,3,1,9,6,3,3,6,1,6,11,1,1,5,2,3,6,2] 1091 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block35 {x : ℕ} (lo : 1123 ≤ x) (hi : x < 1155) :
    a x < 10*x^2+1 := sound [13,2,1,1,2,4,3,5,1,1,8,4,1,2,2,3,3,7,1,3,2,13,2,2,1,2,1,3,2,2,3,2] 1123 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block36 {x : ℕ} (lo : 1155 ≤ x) (hi : x < 1187) :
    a x < 10*x^2+1 := sound [1,10,11,5,7,2,4,1,5,9,4,2,4,1,5,1,7,5,1,3,3,3,3,2,2,1,5,1,1,3,14,4] 1155 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block37 {x : ℕ} (lo : 1187 ≤ x) (hi : x < 1219) :
    a x < 10*x^2+1 := sound [2,2,3,2,3,4,5,1,3,6,1,1,2,2,1,3,2,1,3,2,1,3,2,1,6,4,9,2,3,1,20,3] 1187 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block38 {x : ℕ} (lo : 1219 ≤ x) (hi : x < 1251) :
    a x < 10*x^2+1 := sound [3,5,1,10,3,1,1,3,4,1,3,1,3,8,5,3,5,6,4,8,1,1,2,1,7,3,1,6,5,3,1,3] 1219 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block39 {x : ℕ} (lo : 1251 ≤ x) (hi : x < 1283) :
    a x < 10*x^2+1 := sound [1,3,3,1,9,2,5,4,6,1,1,3,2,1,2,2,1,6,11,18,6,1,9,6,4,3,2,1,1,2,2,1] 1251 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block40 {x : ℕ} (lo : 1283 ≤ x) (hi : x < 1315) :
    a x < 10*x^2+1 := sound [5,1,6,5,2,4,3,2,1,2,3,1,3,6,9,5,2,1,2,2,4,6,4,3,2,2,4,3,5,1,2,4] 1283 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block41 {x : ℕ} (lo : 1315 ≤ x) (hi : x < 1347) :
    a x < 10*x^2+1 := sound [1,2,1,3,5,6,3,8,11,1,2,5,6,2,1,3,6,2,1,2,2,4,3,1,6,2,1,1,2,1,1,2] 1315 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block42 {x : ℕ} (lo : 1347 ≤ x) (hi : x < 1379) :
    a x < 10*x^2+1 := sound [4,9,2,4,3,5,2,7,5,5,6,5,1,3,8,2,4,2,4,7,3,1,1,5,1,1,8,2,1,3,2,1] 1347 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block43 {x : ℕ} (lo : 1379 ≤ x) (hi : x < 1411) :
    a x < 10*x^2+1 := sound [2,4,7,15,1,1,2,4,3,3,6,1,17,1,1,6,2,6,2,2,7,2,1,3,6,2,1,3,1,1,2,2] 1379 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block44 {x : ℕ} (lo : 1411 ≤ x) (hi : x < 1443) :
    a x < 10*x^2+1 := sound [3,9,3,7,3,6,4,5,3,6,14,1,4,8,1,4,2,1,12,3,2,1,2,1,3,6,7,12,6,1,1,3] 1411 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block45 {x : ℕ} (lo : 1443 ≤ x) (hi : x < 1475) :
    a x < 10*x^2+1 := sound [1,3,2,1,3,2,9,7,2,6,3,5,1,1,3,4,1,2,2,1,3,7,3,6,5,3,3,2,3,6,1,1] 1443 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block46 {x : ℕ} (lo : 1475 ≤ x) (hi : x < 1507) :
    a x < 10*x^2+1 := sound [2,3,1,6,2,6,5,1,1,5,1,4,2,2,1,3,5,6,9,2,1,2,6,4,3,6,4,3,1,3,8,1] 1475 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block47 {x : ℕ} (lo : 1507 ≤ x) (hi : x < 1539) :
    a x < 10*x^2+1 := sound [7,2,1,1,18,1,1,6,4,1,2,3,4,5,3,7,3,1,3,8,1,3,8,6,7,6,1,3,3,1,6,3] 1507 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block48 {x : ℕ} (lo : 1539 ≤ x) (hi : x < 1571) :
    a x < 10*x^2+1 := sound [1,1,6,2,6,2,1,1,2,3,3,6,1,4,3,1,1,2,7,1,2,1,3,3,17,1,6,1,1,3,4,4] 1539 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block49 {x : ℕ} (lo : 1571 ≤ x) (hi : x < 1603) :
    a x < 10*x^2+1 := sound [6,3,1,2,3,1,2,5,1,2,3,4,3,3,6,2,2,1,5,1,6,5,3,4,6,3,1,5,1,1,5,4] 1571 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block50 {x : ℕ} (lo : 1603 ≤ x) (hi : x < 1635) :
    a x < 10*x^2+1 := sound [3,3,5,1,2,12,1,6,1,10,2,1,4,2,2,3,2,2,12,2,1,6,3,3,7,2,3,1,2,13,3,5] 1603 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block51 {x : ℕ} (lo : 1635 ≤ x) (hi : x < 1667) :
    a x < 10*x^2+1 := sound [6,1,6,1,3,2,1,1,8,4,1,5,2,1,9,8,3,5,5,4,14,1,3,2,2,3,3,5,1,3,1,1] 1635 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block52 {x : ℕ} (lo : 1667 ≤ x) (hi : x < 1699) :
    a x < 10*x^2+1 := sound [12,4,1,3,3,7,2,1,6,2,3,3,2,2,1,2,1,7,3,2,1,5,3,1,5,1,1,3,4,9,2,1] 1667 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block53 {x : ℕ} (lo : 1699 ≤ x) (hi : x < 1731) :
    a x < 10*x^2+1 := sound [3,3,1,1,2,1,3,8,2,3,5,7,7,3,2,3,2,3,3,2,1,7,2,4,1,3,2,6,5,6,1,5] 1699 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block54 {x : ℕ} (lo : 1731 ≤ x) (hi : x < 1763) :
    a x < 10*x^2+1 := sound [7,1,3,1,1,2,4,6,2,1,9,2,1,3,5,6,1,2,1,3,11,3,4,2,1,4,2,1,6,2,2,3] 1731 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block55 {x : ℕ} (lo : 1763 ≤ x) (hi : x < 1795) :
    a x < 10*x^2+1 := sound [8,2,3,3,11,1,2,2,4,3,2,6,6,1,4,6,1,3,5,5,10,15,1,10,3,1,1,2,1,1,3,4] 1763 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block56 {x : ℕ} (lo : 1795 ≤ x) (hi : x < 1827) :
    a x < 10*x^2+1 := sound [7,3,1,1,6,3,6,8,2,1,3,1,6,2,6,9,3,1,1,3,7,6,2,1,1,3,1,6,5,3,1,9] 1795 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block57 {x : ℕ} (lo : 1827 ≤ x) (hi : x < 1859) :
    a x < 10*x^2+1 := sound [2,4,6,1,1,9,7,1,3,2,1,2,2,1,2,4,3,6,1,1,3,1,4,3,2,1,2,1,4,3,3,9] 1827 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block58 {x : ℕ} (lo : 1859 ≤ x) (hi : x < 1891) :
    a x < 10*x^2+1 := sound [2,2,4,6,4,3,5,1,1,2,1,1,3,2,1,5,2,4,3,2,4,3,3,6,5,5,4,6,3,4,2,3] 1859 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block59 {x : ℕ} (lo : 1891 ≤ x) (hi : x < 1923) :
    a x < 10*x^2+1 := sound [1,11,2,3,9,6,3,3,5,1,8,4,1,11,1,9,11,1,3,2,3,1,2,1,6,2,6,1,3,3,1,6] 1891 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block60 {x : ℕ} (lo : 1923 ≤ x) (hi : x < 1955) :
    a x < 10*x^2+1 := sound [1,4,2,3,4,2,5,1,6,5,3,6,6,9,3,1,1,5,2,1,2,1,4,2,1,3,8,1,4,2,1,1] 1923 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block61 {x : ℕ} (lo : 1955 ≤ x) (hi : x < 1987) :
    a x < 10*x^2+1 := sound [11,4,1,2,2,4,3,2,13,3,2,1,2,1,7,9,10,7,2,3,1,2,2,3,2,1,4,11,10,1,5,1] 1955 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block62 {x : ℕ} (lo : 1987 ≤ x) (hi : x < 2019) :
    a x < 10*x^2+1 := sound [3,2,1,4,2,2,3,8,2,1,12,5,1,8,1,1,3,7,1,8,1,18,3,1,3,2,12,10,8,1,4,2] 1987 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block63 {x : ℕ} (lo : 2019 ≤ x) (hi : x < 2051) :
    a x < 10*x^2+1 := sound [4,1,3,3,1,6,4,1,3,7,7,3,13,3,8,1,3,8,7,3,9,2,1,2,1,1,5,3,7,2,3,6] 2019 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block64 {x : ℕ} (lo : 2051 ≤ x) (hi : x < 2083) :
    a x < 10*x^2+1 := sound [5,1,7,2,1,3,2,2,4,2,1,3,8,1,4,3,2,1,2,8,3,9,1,10,11,2,1,11,5,3,2,2] 2051 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block65 {x : ℕ} (lo : 2083 ≤ x) (hi : x < 2115) :
    a x < 10*x^2+1 := sound [6,2,4,3,6,2,4,2,3,1,3,4,3,5,2,1,2,1,1,18,1,6,2,1,3,3,2,1,2,1,3,2] 2083 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block66 {x : ℕ} (lo : 2115 ≤ x) (hi : x < 2147) :
    a x < 10*x^2+1 := sound [5,6,8,3,1,3,1,1,2,4,9,3,4,3,5,3,9,2,8,1,2,3,6,11,1,1,2,2,7,5,2,3] 2115 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block67 {x : ℕ} (lo : 2147 ≤ x) (hi : x < 2179) :
    a x < 10*x^2+1 := sound [5,1,1,6,6,1,3,3,4,6,7,10,5,1,1,9,2,3,3,1,3,5,3,1,6,2,7,2,1,4,2,4] 2147 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block68 {x : ℕ} (lo : 2179 ≤ x) (hi : x < 2211) :
    a x < 10*x^2+1 := sound [3,5,7,1,2,1,1,2,1,1,2,2,1,3,4,6,3,1,4,2,1,4,2,2,1,6,1,4,6,4,1,2] 2179 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block69 {x : ℕ} (lo : 2211 ≤ x) (hi : x < 2243) :
    a x < 10*x^2+1 := sound [1,3,5,2,15,6,1,3,2,3,6,6,8,3,2,4,1,3,1,6,2,2,6,3,2,6,2,1,1,6,3,3] 2211 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block70 {x : ℕ} (lo : 2243 ≤ x) (hi : x < 2275) :
    a x < 10*x^2+1 := sound [6,1,10,14,3,1,11,1,1,5,1,1,3,2,1,2,2,3,5,1,3,2,1,4,2,2,1,5,4,1,11,1] 2243 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block71 {x : ℕ} (lo : 2275 ≤ x) (hi : x < 2307) :
    a x < 10*x^2+1 := sound [1,3,2,4,3,5,1,2,3,3,9,1,1,8,5,1,2,1,3,3,4,1,8,4,4,3,1,1,2,1,3,5] 2275 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block72 {x : ℕ} (lo : 2307 ≤ x) (hi : x < 2339) :
    a x < 10*x^2+1 := sound [1,1,2,4,6,5,1,6,2,3,4,5,2,1,8,2,3,5,1,7,5,6,1,2,1,1,3,2,3,9,1,3] 2307 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block73 {x : ℕ} (lo : 2339 ≤ x) (hi : x < 2371) :
    a x < 10*x^2+1 := sound [12,3,7,5,1,3,2,3,7,12,7,3,6,2,1,3,4,1,5,1,10,6,2,15,3,3,3,3,1,12,2,7] 2339 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block74 {x : ℕ} (lo : 2371 ≤ x) (hi : x < 2403) :
    a x < 10*x^2+1 := sound [4,2,3,1,2,1,10,3,2,1,12,5,1,2,2,4,2,6,3,6,1,3,8,2,4,3,1,1,2,1,3,8] 2371 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block75 {x : ℕ} (lo : 2403 ≤ x) (hi : x < 2435) :
    a x < 10*x^2+1 := sound [3,6,9,1,1,5,1,4,2,1,21,2,1,3,2,1,15,5,7,3,5,2,1,15,2,1,3,3,3,11,2,10] 2403 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block76 {x : ℕ} (lo : 2435 ≤ x) (hi : x < 2467) :
    a x < 10*x^2+1 := sound [15,4,1,2,1,7,2,1,3,5,3,4,8,1,3,5,4,3,5,2,1,2,1,4,3,2,1,8,1,4,3,4] 2435 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block77 {x : ℕ} (lo : 2467 ≤ x) (hi : x < 2499) :
    a x < 10*x^2+1 := sound [1,5,1,3,3,3,6,2,6,4,3,1,7,5,4,1,8,1,1,5,2,9,6,2,3,3,4,3,8,2,1,3] 2467 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block78 {x : ℕ} (lo : 2499 ≤ x) (hi : x < 2531) :
    a x < 10*x^2+1 := sound [4,6,2,5,1,5,2,3,3,9,4,14,1,1,2,8,6,2,1,3,3,4,10,2,2,3,8,1,4,6,2,1] 2499 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block79 {x : ℕ} (lo : 2531 ≤ x) (hi : x < 2563) :
    a x < 10*x^2+1 := sound [3,1,3,6,5,3,2,9,1,9,1,3,11,6,7,5,1,3,3,2,7,3,2,1,3,1,6,8,3,1,3,1] 2531 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block80 {x : ℕ} (lo : 2563 ≤ x) (hi : x < 2595) :
    a x < 10*x^2+1 := sound [7,5,8,9,2,2,4,3,2,4,2,1,4,2,1,6,2,1,3,9,3,1,3,2,3,3,4,7,3,3,1,8] 2563 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block81 {x : ℕ} (lo : 2595 ≤ x) (hi : x < 2627) :
    a x < 10*x^2+1 := sound [1,4,2,1,7,8,2,1,9,1,12,2,4,3,2,2,1,8,5,1,2,1,1,2,3,4,9,5,3,3,1,1] 2595 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block82 {x : ℕ} (lo : 2627 ≤ x) (hi : x < 2659) :
    a x < 10*x^2+1 := sound [2,2,7,3,8,1,12,4,4,2,1,15,6,3,3,9,1,4,2,6,3,6,2,1,3,3,4,3,2,1,5,2] 2627 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block83 {x : ℕ} (lo : 2659 ≤ x) (hi : x < 2691) :
    a x < 10*x^2+1 := sound [1,2,4,3,9,1,7,8,4,1,2,1,1,2,1,3,3,5,6,3,7,1,6,1,3,2,7,1,3,1,1,3] 2659 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block84 {x : ℕ} (lo : 2691 ≤ x) (hi : x < 2723) :
    a x < 10*x^2+1 := sound [4,1,2,2,1,6,3,1,5,2,1,5,1,4,2,1,7,8,1,4,3,5,13,3,6,7,5,2,1,2,1,4] 2691 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block85 {x : ℕ} (lo : 2723 ≤ x) (hi : x < 2755) :
    a x < 10*x^2+1 := sound [9,1,4,2,1,1,2,2,3,5,4,3,3,1,4,3,3,7,3,3,1,2,3,4,2,1,3,2,2,3,2,1] 2723 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block86 {x : ℕ} (lo : 2755 ≤ x) (hi : x < 2787) :
    a x < 10*x^2+1 := sound [1,9,4,1,6,2,1,5,1,10,5,3,4,5,1,1,15,2,4,3,1,6,2,3,1,3,2,22,2,2,1,2] 2755 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block87 {x : ℕ} (lo : 2787 ≤ x) (hi : x < 2819) :
    a x < 10*x^2+1 := sound [6,3,6,1,4,3,3,1,2,1,3,5,7,1,12,2,1,2,1,3,3,1,4,6,1,4,3,3,1,3,9,1] 2787 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block88 {x : ℕ} (lo : 2819 ≤ x) (hi : x < 2851) :
    a x < 10*x^2+1 := sound [11,1,1,5,3,9,2,4,3,6,3,10,5,3,3,2,1,3,5,15,6,3,1,7,5,4,6,2,2,4,15,4] 2819 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block89 {x : ℕ} (lo : 2851 ≤ x) (hi : x < 2883) :
    a x < 10*x^2+1 := sound [3,2,9,1,15,7,1,6,1,7,2,1,1,20,2,1,3,5,4,5,1,3,5,6,1,6,1,3,3,2,13,2] 2851 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block90 {x : ℕ} (lo : 2883 ≤ x) (hi : x < 2915) :
    a x < 10*x^2+1 := sound [3,4,11,7,1,8,2,1,9,1,12,2,2,1,11,8,7,11,4,1,2,3,3,3,3,6,5,1,7,5,1,3] 2883 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block91 {x : ℕ} (lo : 2915 ≤ x) (hi : x < 2947) :
    a x < 10*x^2+1 := sound [6,2,3,3,1,1,3,1,1,2,1,4,3,9,7,2,1,3,2,4,12,5,2,7,21,1,1,3,4,3,2,2] 2915 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block92 {x : ℕ} (lo : 2947 ≤ x) (hi : x < 2979) :
    a x < 10*x^2+1 := sound [3,5,3,1,2,4,1,9,3,3,2,1,3,3,1,3,5,1,3,5,1,3,3,3,6,2,7,1,6,1,6,2] 2947 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block93 {x : ℕ} (lo : 2979 ≤ x) (hi : x < 3001) :
    a x < 10*x^2+1 := sound [2,15,2,5,3,3,1,6,3,1,3,8,5,1,6,3,10,2,4,4,2,3] 2979 (by decide +kernel) lo hi

theorem finite_bound : OMA.R_oeis_a089348_R1.H1 := by
  intro n hn hmax
  by_cases h1507 : n < 1507
  · by_cases h739 : n < 739
    · by_cases h355 : n < 355
      · by_cases h163 : n < 163
        · by_cases h67 : n < 67
          · by_cases h35 : n < 35
            · exact block0 (by omega) (by omega)
            · exact block1 (by omega) (by omega)
          · by_cases h99 : n < 99
            · exact block2 (by omega) (by omega)
            · by_cases h131 : n < 131
              · exact block3 (by omega) (by omega)
              · exact block4 (by omega) (by omega)
        · by_cases h259 : n < 259
          · by_cases h195 : n < 195
            · exact block5 (by omega) (by omega)
            · by_cases h227 : n < 227
              · exact block6 (by omega) (by omega)
              · exact block7 (by omega) (by omega)
          · by_cases h291 : n < 291
            · exact block8 (by omega) (by omega)
            · by_cases h323 : n < 323
              · exact block9 (by omega) (by omega)
              · exact block10 (by omega) (by omega)
      · by_cases h547 : n < 547
        · by_cases h451 : n < 451
          · by_cases h387 : n < 387
            · exact block11 (by omega) (by omega)
            · by_cases h419 : n < 419
              · exact block12 (by omega) (by omega)
              · exact block13 (by omega) (by omega)
          · by_cases h483 : n < 483
            · exact block14 (by omega) (by omega)
            · by_cases h515 : n < 515
              · exact block15 (by omega) (by omega)
              · exact block16 (by omega) (by omega)
        · by_cases h643 : n < 643
          · by_cases h579 : n < 579
            · exact block17 (by omega) (by omega)
            · by_cases h611 : n < 611
              · exact block18 (by omega) (by omega)
              · exact block19 (by omega) (by omega)
          · by_cases h675 : n < 675
            · exact block20 (by omega) (by omega)
            · by_cases h707 : n < 707
              · exact block21 (by omega) (by omega)
              · exact block22 (by omega) (by omega)
    · by_cases h1123 : n < 1123
      · by_cases h931 : n < 931
        · by_cases h835 : n < 835
          · by_cases h771 : n < 771
            · exact block23 (by omega) (by omega)
            · by_cases h803 : n < 803
              · exact block24 (by omega) (by omega)
              · exact block25 (by omega) (by omega)
          · by_cases h867 : n < 867
            · exact block26 (by omega) (by omega)
            · by_cases h899 : n < 899
              · exact block27 (by omega) (by omega)
              · exact block28 (by omega) (by omega)
        · by_cases h1027 : n < 1027
          · by_cases h963 : n < 963
            · exact block29 (by omega) (by omega)
            · by_cases h995 : n < 995
              · exact block30 (by omega) (by omega)
              · exact block31 (by omega) (by omega)
          · by_cases h1059 : n < 1059
            · exact block32 (by omega) (by omega)
            · by_cases h1091 : n < 1091
              · exact block33 (by omega) (by omega)
              · exact block34 (by omega) (by omega)
      · by_cases h1315 : n < 1315
        · by_cases h1219 : n < 1219
          · by_cases h1155 : n < 1155
            · exact block35 (by omega) (by omega)
            · by_cases h1187 : n < 1187
              · exact block36 (by omega) (by omega)
              · exact block37 (by omega) (by omega)
          · by_cases h1251 : n < 1251
            · exact block38 (by omega) (by omega)
            · by_cases h1283 : n < 1283
              · exact block39 (by omega) (by omega)
              · exact block40 (by omega) (by omega)
        · by_cases h1411 : n < 1411
          · by_cases h1347 : n < 1347
            · exact block41 (by omega) (by omega)
            · by_cases h1379 : n < 1379
              · exact block42 (by omega) (by omega)
              · exact block43 (by omega) (by omega)
          · by_cases h1443 : n < 1443
            · exact block44 (by omega) (by omega)
            · by_cases h1475 : n < 1475
              · exact block45 (by omega) (by omega)
              · exact block46 (by omega) (by omega)
  · by_cases h2243 : n < 2243
    · by_cases h1859 : n < 1859
      · by_cases h1667 : n < 1667
        · by_cases h1571 : n < 1571
          · by_cases h1539 : n < 1539
            · exact block47 (by omega) (by omega)
            · exact block48 (by omega) (by omega)
          · by_cases h1603 : n < 1603
            · exact block49 (by omega) (by omega)
            · by_cases h1635 : n < 1635
              · exact block50 (by omega) (by omega)
              · exact block51 (by omega) (by omega)
        · by_cases h1763 : n < 1763
          · by_cases h1699 : n < 1699
            · exact block52 (by omega) (by omega)
            · by_cases h1731 : n < 1731
              · exact block53 (by omega) (by omega)
              · exact block54 (by omega) (by omega)
          · by_cases h1795 : n < 1795
            · exact block55 (by omega) (by omega)
            · by_cases h1827 : n < 1827
              · exact block56 (by omega) (by omega)
              · exact block57 (by omega) (by omega)
      · by_cases h2051 : n < 2051
        · by_cases h1955 : n < 1955
          · by_cases h1891 : n < 1891
            · exact block58 (by omega) (by omega)
            · by_cases h1923 : n < 1923
              · exact block59 (by omega) (by omega)
              · exact block60 (by omega) (by omega)
          · by_cases h1987 : n < 1987
            · exact block61 (by omega) (by omega)
            · by_cases h2019 : n < 2019
              · exact block62 (by omega) (by omega)
              · exact block63 (by omega) (by omega)
        · by_cases h2147 : n < 2147
          · by_cases h2083 : n < 2083
            · exact block64 (by omega) (by omega)
            · by_cases h2115 : n < 2115
              · exact block65 (by omega) (by omega)
              · exact block66 (by omega) (by omega)
          · by_cases h2179 : n < 2179
            · exact block67 (by omega) (by omega)
            · by_cases h2211 : n < 2211
              · exact block68 (by omega) (by omega)
              · exact block69 (by omega) (by omega)
    · by_cases h2627 : n < 2627
      · by_cases h2435 : n < 2435
        · by_cases h2339 : n < 2339
          · by_cases h2275 : n < 2275
            · exact block70 (by omega) (by omega)
            · by_cases h2307 : n < 2307
              · exact block71 (by omega) (by omega)
              · exact block72 (by omega) (by omega)
          · by_cases h2371 : n < 2371
            · exact block73 (by omega) (by omega)
            · by_cases h2403 : n < 2403
              · exact block74 (by omega) (by omega)
              · exact block75 (by omega) (by omega)
        · by_cases h2531 : n < 2531
          · by_cases h2467 : n < 2467
            · exact block76 (by omega) (by omega)
            · by_cases h2499 : n < 2499
              · exact block77 (by omega) (by omega)
              · exact block78 (by omega) (by omega)
          · by_cases h2563 : n < 2563
            · exact block79 (by omega) (by omega)
            · by_cases h2595 : n < 2595
              · exact block80 (by omega) (by omega)
              · exact block81 (by omega) (by omega)
      · by_cases h2819 : n < 2819
        · by_cases h2723 : n < 2723
          · by_cases h2659 : n < 2659
            · exact block82 (by omega) (by omega)
            · by_cases h2691 : n < 2691
              · exact block83 (by omega) (by omega)
              · exact block84 (by omega) (by omega)
          · by_cases h2755 : n < 2755
            · exact block85 (by omega) (by omega)
            · by_cases h2787 : n < 2787
              · exact block86 (by omega) (by omega)
              · exact block87 (by omega) (by omega)
        · by_cases h2915 : n < 2915
          · by_cases h2851 : n < 2851
            · exact block88 (by omega) (by omega)
            · by_cases h2883 : n < 2883
              · exact block89 (by omega) (by omega)
              · exact block90 (by omega) (by omega)
          · by_cases h2947 : n < 2947
            · exact block91 (by omega) (by omega)
            · by_cases h2979 : n < 2979
              · exact block92 (by omega) (by omega)
              · exact block93 (by omega) (by omega)
end A089348Finite

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := A089348Finite.finite_bound
