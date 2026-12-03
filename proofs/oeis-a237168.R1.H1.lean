import OMAReductions.R_oeis_a237168_R1

namespace TotientPairs

def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

def testPrime (x : ℕ) : Bool :=
  if x < 17689 then decide (2 ≤ x) &&
    trialDivisors.all (fun d => x == d || x % d != 0)
  else decide x.Prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem divisor_table : ∀ p : Fin 134, p.val.Prime → p.val ∈ trialDivisors := by decide

theorem testPrime_correct (x : ℕ) : testPrime x = true ↔ x.Prime := by
  by_cases hx : x < 17689
  · simp only [testPrime, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hl,ht⟩
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
      have hb : x.minFac < 134 := by
        by_contra! h
        nlinarith
      have hmf := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ht x.minFac (divisor_table ⟨x.minFac,hb⟩ hmf) with h | h
      · exact hp (h.symm ▸ hmf)
      · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
    · intro hp
      refine ⟨hp.two_le, fun d hd => ?_⟩
      by_cases h : x % d = 0
      · have hall : ∀ z ∈ trialDivisors, z ≠ 1 := by decide
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with e | e
        · exact False.elim (hall d hd e)
        · exact Or.inl e.symm
      · exact Or.inr h
  · simp [testPrime,hx]


def options : List ℕ := [7, 11, 13, 17, 37, 41, 53, 61, 97, 151, 181, 197, 227, 233, 251, 269, 277, 397, 433, 457, 487, 541, 557, 593, 743]

open OMA.S_oeis_a237168

def eligible (p : ℕ) : Prop :=
  p.Prime ∧ (Nat.totient (p+1) - 1).Prime ∧ (Nat.totient (p+1) + 1).Prime

def testEligible (p : ℕ) : Bool :=
  testPrime p && testPrime (Nat.totient (p+1) - 1) && testPrime (Nat.totient (p+1) + 1)

theorem eligible_of_test {p : ℕ} (h : testEligible p = true) : eligible p := by
  simp only [testEligible,Bool.and_eq_true,testPrime_correct] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem options_verified : options.all testEligible = true := by decide

abbrev Row := ℕ

def validRow (n p : ℕ) : Bool :=
  if n ≤ 12 then true else
    let q := 2*n-1-2*p
    decide (p ∈ options ∧ 2*p+q+1 = 2*n) && testPrime q

def Good (n : ℕ) := 12 < n → 0 < a n

theorem good_of_row (n p : ℕ) (h : validRow n p = true) : Good n := by
  intro hn
  let q := 2*n-1-2*p
  rw [validRow,if_neg (by omega : ¬ n ≤ 12)] at h
  change (decide (p ∈ options ∧ 2*p+q+1 = 2*n) && testPrime q) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,testPrime_correct] at h
  obtain ⟨hp,hm,ha⟩ := eligible_of_test (List.all_eq_true.mp options_verified p h.1.1)
  have hw : P n p q := ⟨h.1.2,hp,h.2,hm,ha⟩
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite :=
    ((Set.finite_le_nat (2*n)).prod (Set.finite_le_nat (2*n))).subset (by
      rintro ⟨u,v⟩ ht
      change P n u v at ht
      have he := ht.1
      change u ≤ 2*n ∧ v ≤ 2*n
      omega)
  exact (Set.ncard_pos hf).mpr ⟨(p,q),hw⟩


def Covered (n : ℕ) : Prop := ∀ j, 0 < j → j ≤ n → Good j

def verify (n : ℕ) : List Row → Bool
  | [] => true
  | r::rs => validRow (n+1) r && verify (n+1) rs

theorem start : Covered 0 := by intro j h h'; omega

theorem advance {n : ℕ} (rs : List Row) (hc : Covered n)
    (hv : verify n rs = true) : Covered (n+rs.length) := by
  induction rs generalizing n with
  | nil => exact hc
  | cons r rs ih =>
    simp only [verify,Bool.and_eq_true] at hv
    have hs : Covered (n+1) := by
      intro j hj hle
      by_cases he : j=n+1
      · exact he ▸ good_of_row _ r hv.1
      · exact hc j hj (by omega)
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih hs hv.2


set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block40 : Covered 40 := advance [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 7, 11, 7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 7, 11, 7, 7, 11, 7, 11, 11, 7, 11, 17, 7, 7, 17, 13] start (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block80 : Covered 80 := advance [7, 11, 7, 7, 11, 37, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 7, 17, 7, 17, 11, 7, 7, 41, 13, 11] block40 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block120 : Covered 120 := advance [11, 7, 7, 53, 61, 7, 11, 13, 7, 11, 7, 13, 11, 7, 11, 17, 7, 7, 17, 13, 11, 11, 7, 7, 41, 7, 7, 11, 13, 11, 11, 13, 7, 17, 61, 17, 11, 61, 7, 41] block80 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block160 : Covered 160 := advance [7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 11, 11, 7, 13, 53, 7, 11, 17, 7, 11, 41, 7, 7, 53, 13, 7, 11, 7, 7, 11, 37, 11, 11, 7, 13, 17, 37, 11, 17, 13] block120 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block200 : Covered 200 := advance [7, 41, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 7, 17, 61, 7, 11, 37, 13, 11, 7, 7, 17, 7, 11, 11, 7, 11, 53, 13, 7, 17, 13, 7, 11, 37, 7, 11, 7, 13] block160 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block240 : Covered 240 := advance [11, 7, 11, 17, 13, 7, 17, 7, 17, 11, 37, 7, 197, 13, 41, 11, 7, 7, 53, 61, 11, 11, 7, 7, 41, 97, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11] block200 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block280 : Covered 280 := advance [7, 11, 11, 13, 11, 17, 7, 17, 17, 151, 7, 41, 7, 37, 11, 61, 7, 41, 7, 61, 11, 7, 11, 53, 13, 11, 17, 7, 7, 41, 37, 11, 11, 13, 13, 197, 37, 7, 17, 151] block240 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block320 : Covered 320 := advance [7, 11, 37, 13, 11, 7, 13, 17, 7, 11, 17, 7, 7, 197, 13, 7, 11, 13, 13, 11, 7, 13, 17, 7, 11, 17, 7, 7, 197, 13, 7, 11, 13, 7, 11, 7, 7, 11, 37, 11] block280 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block360 : Covered 360 := advance [11, 13, 7, 17, 151, 17, 11, 7, 7, 41, 7, 11, 11, 7, 11, 197, 7, 7, 17, 13, 11, 11, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 7, 17, 13, 17, 11, 7, 13, 53] block320 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block400 : Covered 400 := advance [37, 7, 17, 13, 41, 11, 7, 13, 53, 61, 7, 17, 13, 7, 11, 37, 7, 11, 7, 13, 11, 61, 7, 17, 13, 7, 11, 7, 13, 11, 61, 7, 17, 7, 53, 11, 37, 11, 53, 13] block360 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block440 : Covered 440 := advance [7, 17, 61, 17, 11, 7, 13, 41, 37, 11, 17, 7, 7, 197, 181, 11, 11, 7, 7, 41, 7, 7, 11, 13, 11, 11, 7, 13, 17, 151, 11, 17, 13, 7, 41, 7, 7, 11, 7, 11] block400 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block480 : Covered 480 := advance [11, 13, 11, 17, 13, 7, 17, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 61, 7, 233, 7, 37, 11, 37, 7, 41, 13, 41, 11, 7, 13, 269, 61, 7, 17, 7, 37, 11] block440 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block520 : Covered 520 := advance [7, 11, 41, 7, 11, 17, 13, 11, 227, 13, 7, 53, 7, 17, 11, 7, 11, 197, 7, 11, 17, 13, 7, 197, 13, 7, 11, 37, 13, 11, 37, 7, 17, 7, 41, 11, 7, 7, 197, 13] block480 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block560 : Covered 560 := advance [11, 11, 7, 7, 41, 37, 7, 11, 13, 13, 11, 7, 7, 17, 61, 11, 11, 7, 7, 41, 97, 7, 11, 13, 13, 11, 37, 13, 17, 61, 7, 17, 7, 7, 11, 7, 11, 11, 7, 11] block520 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block600 : Covered 600 := advance [17, 7, 11, 17, 13, 7, 41, 13, 7, 11, 61, 7, 11, 97, 13, 11, 61, 13, 17, 151, 37, 17, 7, 7, 41, 37, 11, 11, 7, 13, 197, 37, 7, 17, 13, 37, 11, 7, 13, 41] block560 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block640 : Covered 640 := advance [7, 11, 17, 7, 11, 41, 13, 7, 197, 13, 17, 11, 37, 7, 53, 7, 41, 11, 7, 11, 227, 7, 7, 17, 13, 7, 11, 13, 13, 11, 37, 7, 17, 37, 41, 11, 7, 13, 53, 151] block600 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block680 : Covered 680 := advance [11, 17, 13, 37, 233, 7, 7, 41, 7, 11, 11, 7, 7, 53, 13, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 7, 7, 17, 61, 7, 11, 13, 13, 11, 37, 13, 17, 37, 41] block640 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block720 : Covered 720 := advance [17, 37, 37, 269, 433, 37, 41, 7, 37, 41, 7, 11, 41, 7, 11, 197, 13, 7, 53, 13, 17, 11, 61, 13, 41, 61, 7, 17, 97, 61, 11, 7, 13, 53, 61, 11, 17, 13, 7, 251] block680 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block760 : Covered 760 := advance [7, 7, 11, 7, 11, 11, 7, 11, 17, 13, 7, 17, 7, 7, 11, 97, 7, 11, 13, 13, 11, 37, 7, 17, 61, 41, 11, 7, 7, 233, 7, 7, 11, 7, 11, 11, 7, 11, 17, 13] block720 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block800 : Covered 800 := advance [11, 17, 7, 17, 41, 61, 11, 41, 7, 53, 41, 181, 7, 197, 13, 61, 11, 37, 7, 53, 37, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 7, 17, 11, 151, 7, 53, 7, 53] block760 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block840 : Covered 840 := advance [11, 61, 11, 197, 13, 7, 17, 7, 17, 11, 7, 7, 41, 7, 11, 11, 7, 7, 53, 13, 7, 11, 13, 13, 11, 7, 13, 17, 37, 11, 17, 13, 41, 227, 151, 7, 53, 37, 7, 11] block800 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block880 : Covered 880 := advance [7, 7, 11, 37, 11, 11, 13, 13, 17, 541, 17, 17, 61, 7, 41, 7, 7, 11, 97, 11, 11, 7, 13, 17, 61, 11, 17, 7, 7, 41, 37, 11, 11, 7, 13, 41, 97, 7, 17, 13] block840 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block920 : Covered 920 := advance [7, 11, 97, 7, 11, 37, 7, 11, 97, 13, 11, 37, 13, 17, 61, 7, 17, 37, 7, 11, 7, 7, 11, 37, 11, 11, 13, 7, 17, 61, 17, 11, 7, 13, 41, 61, 11, 17, 7, 53] block880 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block960 : Covered 960 := advance [41, 61, 7, 53, 13, 37, 11, 61, 13, 41, 7, 37, 17, 457, 11, 41, 13, 7, 197, 433, 7, 11, 7, 7, 11, 7, 7, 11, 13, 11, 11, 7, 13, 17, 61, 11, 17, 7, 53, 233] block920 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1000 : Covered 1000 := advance [7, 11, 197, 7, 11, 251, 13, 11, 53, 13, 17, 41, 7, 7, 41, 37, 11, 11, 13, 13, 41, 7, 7, 17, 61, 11, 11, 13, 13, 53, 37, 17, 17, 7, 41, 197, 7, 11, 227, 13] block960 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1040 : Covered 1040 := advance [7, 197, 13, 7, 11, 7, 7, 11, 7, 11, 11, 13, 7, 17, 13, 7, 11, 61, 13, 11, 7, 7, 17, 37, 11, 11, 7, 13, 53, 181, 11, 17, 13, 7, 41, 37, 17, 11, 7, 13] block1000 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1080 : Covered 1080 := advance [41, 7, 11, 17, 13, 11, 41, 7, 7, 41, 7, 7, 11, 13, 11, 11, 7, 13, 17, 61, 11, 17, 7, 7, 233, 457, 11, 11, 13, 13, 197, 7, 7, 17, 61, 7, 11, 7, 7, 11] block1040 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1120 : Covered 1120 := advance [37, 11, 11, 7, 13, 17, 37, 7, 17, 13, 41, 11, 37, 13, 53, 61, 7, 17, 97, 233, 11, 37, 13, 227, 61, 37, 17, 37, 7, 41, 7, 41, 11, 7, 11, 227, 13, 7, 17, 13] block1080 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1160 : Covered 1160 := advance [17, 11, 397, 13, 53, 7, 7, 17, 7, 11, 11, 13, 7, 53, 13, 17, 11, 61, 13, 251, 7, 7, 17, 7, 11, 11, 13, 7, 233, 13, 7, 11, 97, 7, 11, 7, 13, 11, 37, 11] block1120 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1200 : Covered 1200 := advance [17, 7, 7, 17, 61, 11, 11, 13, 13, 233, 37, 17, 17, 7, 41, 41, 7, 7, 53, 13, 7, 11, 7, 13, 11, 7, 11, 17, 13, 11, 17, 13, 7, 53, 61, 7, 11, 7, 7, 11] block1160 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1240 : Covered 1240 := advance [97, 7, 11, 7, 13, 11, 7, 11, 17, 13, 11, 17, 7, 17, 41, 7, 11, 251, 7, 11, 227, 13, 11, 53, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 11, 17, 7, 17, 53, 61] block1200 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1280 : Covered 1280 := advance [7, 53, 13, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 151, 17, 251, 37, 7, 41, 37, 41, 11, 97, 13, 197, 37, 7, 17, 61, 37, 11, 7, 13, 41, 37, 7, 17, 7, 41] block1240 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1320 : Covered 1320 := advance [11, 7, 7, 227, 13, 7, 11, 13, 13, 11, 61, 13, 17, 97, 61, 17, 7, 37, 197, 61, 11, 41, 7, 7, 53, 97, 11, 11, 13, 13, 41, 7, 17, 17, 181, 7, 41, 7, 53, 11] block1280 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1360 : Covered 1360 := advance [97, 11, 53, 7, 53, 17, 37, 11, 53, 13, 7, 53, 37, 17, 11, 7, 7, 41, 7, 11, 11, 13, 7, 197, 13, 7, 11, 37, 7, 11, 7, 7, 11, 7, 11, 11, 7, 11, 17, 13] block1320 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1400 : Covered 1400 := advance [7, 17, 7, 7, 11, 37, 7, 11, 13, 13, 11, 7, 7, 17, 151, 11, 11, 7, 13, 41, 37, 7, 17, 7, 41, 11, 37, 11, 53, 13, 7, 17, 37, 17, 11, 7, 13, 41, 277, 11] block1360 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1440 : Covered 1440 := advance [17, 7, 7, 233, 61, 7, 11, 7, 7, 11, 61, 11, 11, 13, 13, 17, 7, 17, 17, 181, 11, 227, 13, 7, 41, 7, 17, 11, 7, 11, 197, 13, 7, 17, 13, 7, 11, 7, 13, 11] block1400 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1480 : Covered 1480 := advance [97, 11, 17, 13, 61, 17, 7, 17, 53, 61, 7, 53, 13, 37, 11, 7, 13, 41, 7, 11, 17, 7, 11, 227, 13, 7, 41, 13, 17, 11, 7, 13, 197, 97, 11, 17, 7, 61, 53, 61] block1440 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1520 : Covered 1520 := advance [11, 53, 13, 7, 41, 7, 17, 11, 7, 11, 557, 7, 7, 17, 13, 11, 11, 13, 13, 41, 37, 17, 17, 397, 41, 197, 7, 7, 233, 61, 11, 11, 7, 13, 743, 37, 7, 17, 7, 41] block1480 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1560 : Covered 1560 := advance [11, 37, 11, 227, 13, 7, 17, 7, 17, 11, 61, 7, 197, 13, 53, 11, 37, 7, 53, 61, 7, 11, 37, 13, 11, 61, 7, 17, 7, 151, 11, 7, 11, 53, 13, 11, 17, 13, 17, 41] block1520 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1600 : Covered 1600 := advance [61, 7, 53, 397, 53, 11, 7, 7, 227, 151, 11, 11, 13, 13, 41, 7, 17, 17, 37, 11, 41, 13, 41, 53, 541, 17, 53, 277, 7, 233, 7, 7, 11, 277, 11, 11, 13, 7, 17, 151] block1560 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1640 : Covered 1640 := advance [7, 11, 7, 13, 11, 37, 11, 17, 7, 41, 17, 7, 11, 53, 13, 7, 233, 7, 17, 11, 37, 7, 41, 13, 41, 11, 277, 13, 227, 61, 37, 17, 7, 7, 41, 7, 7, 11, 13, 11] block1600 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1680 : Covered 1680 := advance [11, 13, 7, 17, 61, 17, 11, 37, 13, 41, 151, 37, 17, 277, 53, 41, 7, 7, 233, 181, 7, 11, 13, 7, 11, 37, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11, 11, 13, 7, 53] block1640 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1720 : Covered 1720 := advance [7, 17, 11, 487, 11, 227, 7, 7, 17, 61, 11, 11, 7, 7, 41, 151, 11, 11, 13, 13, 41, 7, 7, 17, 433, 11, 11, 13, 13, 53, 7, 17, 17, 7, 11, 197, 13, 11, 53, 13] block1680 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1760 : Covered 1760 := advance [17, 41, 37, 7, 53, 61, 41, 11, 277, 13, 197, 7, 37, 17, 61, 7, 41, 7, 7, 11, 7, 7, 11, 13, 11, 11, 13, 13, 17, 181, 17, 17, 7, 37, 269, 61, 7, 41, 13, 53] block1720 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1800 : Covered 1800 := advance [11, 37, 7, 233, 61, 7, 11, 37, 13, 11, 7, 7, 17, 7, 11, 11, 7, 7, 197, 13, 7, 11, 13, 13, 11, 7, 7, 17, 277, 11, 11, 13, 7, 233, 61, 17, 11, 7, 7, 41] block1760 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1840 : Covered 1840 := advance [37, 11, 11, 7, 13, 41, 37, 11, 17, 13, 7, 41, 151, 7, 11, 7, 13, 11, 7, 11, 17, 13, 7, 17, 13, 7, 11, 37, 7, 11, 61, 13, 11, 37, 13, 17, 7, 41, 17, 61] block1800 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1880 : Covered 1880 := advance [11, 227, 7, 7, 41, 7, 11, 11, 13, 11, 197, 13, 7, 17, 151, 7, 11, 7, 13, 11, 97, 7, 17, 13, 53, 11, 7, 13, 53, 61, 7, 17, 13, 7, 11, 37, 7, 11, 277, 13] block1840 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1920 : Covered 1920 := advance [11, 151, 13, 17, 151, 37, 17, 7, 53, 41, 7, 7, 197, 13, 11, 11, 7, 13, 53, 61, 11, 17, 13, 7, 41, 7, 17, 11, 7, 11, 41, 13, 11, 17, 13, 17, 53, 7, 7, 53] block1880 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block1960 : Covered 1960 := advance [37, 11, 11, 7, 13, 41, 37, 11, 17, 13, 7, 197, 7, 7, 11, 37, 11, 11, 7, 13, 17, 61, 11, 17, 13, 7, 197, 7, 17, 11, 61, 7, 41, 13, 53, 11, 97, 13, 227, 61] block1920 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2000 : Covered 2000 := advance [7, 17, 7, 37, 11, 7, 7, 41, 7, 11, 11, 7, 7, 557, 13, 11, 11, 13, 7, 41, 7, 17, 11, 277, 11, 41, 13, 61, 17, 151, 7, 53, 37, 53, 11, 37, 13, 53, 37, 41] block1960 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2040 : Covered 2040 := advance [17, 7, 37, 197, 541, 11, 41, 7, 7, 251, 7, 11, 11, 7, 11, 197, 7, 7, 17, 13, 7, 11, 13, 13, 11, 61, 13, 17, 97, 181, 17, 7, 7, 197, 61, 7, 11, 13, 13, 11] block2000 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2080 : Covered 2080 := advance [37, 13, 17, 7, 41, 17, 7, 11, 227, 13, 11, 41, 7, 7, 41, 61, 7, 11, 13, 13, 11, 37, 7, 17, 61, 37, 11, 61, 13, 41, 7, 7, 17, 7, 11, 11, 7, 11, 53, 13] block2040 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2120 : Covered 2120 := advance [11, 17, 13, 7, 269, 7, 7, 11, 277, 11, 11, 13, 13, 17, 433, 7, 17, 61, 53, 11, 37, 13, 53, 37, 41, 17, 37, 7, 53, 151, 41, 11, 7, 13, 251, 7, 7, 17, 13, 11] block2080 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2160 : Covered 2160 := advance [11, 7, 7, 197, 61, 11, 11, 7, 7, 41, 61, 11, 11, 7, 13, 197, 7, 7, 17, 13, 11, 11, 7, 7, 233, 37, 11, 11, 7, 13, 41, 7, 11, 17, 13, 7, 41, 13, 17, 11] block2120 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2200 : Covered 2200 := advance [97, 13, 41, 37, 151, 17, 37, 37, 53, 61, 7, 41, 37, 37, 11, 7, 7, 41, 37, 11, 11, 7, 13, 53, 181, 7, 17, 13, 7, 11, 61, 13, 11, 7, 13, 17, 61, 11, 17, 13] block2160 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2240 : Covered 2240 := advance [37, 53, 7, 17, 41, 7, 11, 197, 13, 11, 41, 7, 17, 269, 151, 11, 53, 7, 7, 41, 151, 11, 11, 13, 13, 197, 97, 7, 17, 61, 7, 11, 7, 13, 11, 7, 11, 17, 7, 11] block2200 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2280 : Covered 2280 := advance [17, 13, 11, 197, 13, 17, 197, 7, 7, 593, 181, 11, 11, 7, 13, 227, 61, 11, 17, 13, 7, 41, 37, 7, 11, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 37, 17, 233] block2240 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2320 : Covered 2320 := advance [7, 7, 41, 37, 11, 11, 13, 7, 233, 61, 7, 11, 61, 13, 11, 37, 13, 17, 7, 41, 17, 61, 7, 227, 13, 7, 11, 61, 7, 11, 37, 13, 11, 277, 13, 17, 181, 7, 17, 61] block2280 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2360 : Covered 2360 := advance [37, 11, 61, 13, 41, 7, 7, 17, 7, 11, 11, 7, 7, 53, 13, 7, 11, 13, 7, 11, 277, 13, 11, 7, 13, 17, 7, 11, 17, 13, 11, 41, 7, 17, 53, 37, 11, 227, 7, 41] block2320 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2400 : Covered 2400 := advance [41, 37, 11, 53, 13, 37, 41, 7, 7, 41, 97, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 7, 17, 53, 61, 7, 251, 13, 53, 11, 151, 13, 557, 433, 97, 17, 37, 7, 251] block2360 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2440 : Covered 2440 := advance [7, 7, 11, 7, 11, 11, 7, 7, 17, 13, 11, 11, 13, 7, 53, 7, 17, 11, 97, 11, 41, 13, 7, 17, 151, 17, 11, 61, 13, 251, 37, 37, 17, 37, 41, 41, 37, 7, 197, 181] block2400 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2480 : Covered 2480 := advance [41, 11, 7, 13, 53, 7, 11, 17, 13, 11, 197, 7, 17, 53, 61, 11, 41, 13, 7, 53, 61, 7, 11, 97, 13, 11, 7, 13, 17, 61, 11, 17, 7, 7, 233, 7, 11, 11, 7, 11] block2440 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2520 : Covered 2520 := advance [197, 13, 7, 17, 13, 7, 11, 151, 13, 11, 7, 7, 17, 7, 11, 11, 13, 11, 197, 13, 7, 17, 37, 7, 11, 37, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11, 11, 7, 7, 41] block2480 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2560 : Covered 2560 := advance [37, 11, 11, 13, 13, 41, 7, 17, 17, 61, 11, 53, 7, 37, 41, 97, 7, 41, 13, 53, 11, 37, 13, 233, 61, 7, 17, 7, 37, 11, 7, 11, 41, 13, 11, 17, 7, 7, 53, 151] block2520 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2600 : Covered 2600 := advance [7, 11, 13, 7, 11, 61, 7, 11, 97, 13, 11, 61, 13, 17, 181, 37, 17, 37, 53, 41, 7, 41, 53, 7, 11, 557, 13, 11, 197, 13, 7, 41, 7, 17, 11, 151, 7, 41, 13, 61] block2560 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2640 : Covered 2640 := advance [11, 7, 13, 53, 61, 7, 17, 13, 97, 11, 37, 7, 53, 37, 41, 11, 97, 13, 227, 151, 7, 17, 7, 7, 11, 7, 11, 11, 13, 11, 17, 13, 17, 17, 61, 17, 53, 7, 53, 41] block2600 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2680 : Covered 2680 := advance [97, 11, 53, 7, 61, 41, 7, 7, 197, 13, 11, 11, 13, 13, 41, 7, 17, 17, 7, 11, 269, 7, 11, 197, 13, 11, 53, 13, 7, 53, 97, 17, 11, 7, 13, 197, 37, 11, 17, 13] block2640 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2720 : Covered 2720 := advance [7, 41, 7, 17, 11, 37, 11, 233, 13, 41, 17, 37, 17, 53, 151, 41, 197, 7, 37, 233, 7, 11, 41, 7, 11, 227, 7, 11, 197, 13, 7, 227, 13, 7, 11, 7, 7, 11, 397, 11] block2680 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2760 : Covered 2760 := advance [11, 13, 7, 17, 151, 7, 11, 7, 7, 11, 37, 7, 11, 13, 13, 11, 37, 13, 17, 541, 37, 17, 7, 37, 41, 7, 7, 41, 7, 11, 11, 13, 11, 197, 13, 17, 17, 7, 7, 41] block2720 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2800 : Covered 2800 := advance [7, 11, 11, 13, 11, 41, 7, 7, 17, 61, 7, 11, 7, 13, 11, 37, 11, 17, 13, 41, 17, 61, 17, 227, 433, 7, 197, 37, 7, 11, 37, 7, 11, 7, 13, 11, 37, 7, 17, 13] block2760 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2840 : Covered 2840 := advance [37, 11, 7, 13, 41, 97, 11, 17, 13, 233, 197, 61, 17, 53, 61, 37, 53, 97, 7, 41, 61, 37, 11, 37, 13, 41, 7, 7, 17, 181, 7, 11, 7, 7, 11, 7, 7, 11, 13, 11] block2800 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2880 : Covered 2880 := advance [11, 7, 13, 17, 151, 11, 17, 13, 7, 233, 97, 7, 11, 7, 13, 11, 37, 7, 17, 13, 37, 11, 7, 13, 41, 7, 11, 17, 13, 11, 41, 13, 17, 53, 181, 7, 53, 7, 7, 11] block2840 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2920 : Covered 2920 := advance [61, 7, 11, 13, 13, 11, 61, 13, 17, 61, 61, 17, 37, 197, 53, 37, 7, 53, 7, 41, 11, 151, 7, 53, 13, 37, 11, 7, 13, 41, 7, 11, 17, 7, 11, 41, 13, 7, 197, 13] block2880 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block2960 : Covered 2960 := advance [7, 11, 97, 13, 11, 97, 7, 17, 7, 61, 11, 7, 7, 227, 13, 7, 11, 7, 13, 11, 7, 7, 17, 13, 11, 11, 7, 7, 53, 541, 11, 11, 13, 13, 41, 7, 17, 17, 7, 11] block2920 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem block3000 : Covered 3000 := advance [41, 13, 11, 53, 13, 17, 41, 37, 7, 41, 7, 37, 11, 277, 11, 41, 7, 37, 17, 151, 11, 41, 13, 7, 233, 37, 17, 11, 37, 13, 227, 61, 41, 17, 61, 61, 233, 7, 37, 593] block2960 (by decide)

end TotientPairs

theorem OMA.solution : OMA.R_oeis_a237168_R1.H1 := fun n hn hb => TotientPairs.block3000 n (by omega) hb hn
