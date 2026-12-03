import OMAReductions.R_oeis_a261628_R1

namespace A261628Finite
open OMA.S_oeis_a261628

private def commonMultiple : ℕ := 69720375229712477164533808935312303556800

private def covers (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (commonMultiple % (start+j+1) = 0) && covers start j

private theorem divides_of_covers {start len : ℕ} (h : covers start len = true)
    {q : ℕ} (lo : start < q) (hi : q ≤ start+len) : q ∣ commonMultiple := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : q = start+len+1
    · exact e ▸ Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
private theorem complete {q : ℕ} (lo : 0<q) (hi : q≤100) : q ∣ commonMultiple :=
  divides_of_covers (start:=0) (len:=100) (by decide +kernel) lo hi

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p.sqrt ≤ 100 ∧ p.gcd commonMultiple = 1)

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest,decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro q hq hroot hdvd
  have hg := Nat.dvd_gcd hdvd (complete (by omega) (hroot.trans h.2.1))
  rw [h.2.2, Nat.dvd_one] at hg
  omega


private def verified (p : ℕ) : Bool :=
  if p ≤ 100 then decide p.Prime else primeTest p

private theorem verified_sound {p : ℕ} (h : verified p = true) : p.Prime := by
  unfold verified at h
  split at h
  · exact of_decide_eq_true h
  · exact primeTest_sound h

private def logIndex (n : ℕ) := Nat.log2 ((5*n)^8)

private def test (n p : ℕ) : Bool :=
  (((decide (0<n ∧ 2^(logIndex n) ≤ (5*n)^8 ∧
      (800*p)^2 < (2*n)*(69*logIndex n)^2) && verified p) &&
      verified (n-(p*np n-1))) && verified (n+(p*np n-1)))

private def Conclusion (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (p:ℝ) < Real.sqrt (2*n)*Real.log (5*n) ∧
    (n-(p*np n-1)).Prime ∧ (n+(p*np n-1)).Prime

private theorem witness {n p : ℕ} (h : test n p = true) : Conclusion n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨p,verified_sound h.1.1.2,?_,verified_sound h.1.2,verified_sound h.2⟩
  obtain ⟨hn,hpow,hnum⟩ := h.1.1.1
  let l := logIndex n
  have hrpow : (2:ℝ)^l ≤ (5*(n:ℝ))^8 := by exact_mod_cast hpow
  have hl := Real.log_le_log (show (0:ℝ)<2^l by positivity) hrpow
  rw [Real.log_pow,Real.log_pow] at hl
  norm_num at hl
  have htwo : (69/100:ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
  have hb : (69*(l:ℝ))/800 ≤ Real.log (5*(n:ℝ)) := by
    have := mul_le_mul_of_nonneg_left htwo (show (0:ℝ)≤l by positivity)
    linarith
  have hs : (800*(p:ℝ))^2 < (Real.sqrt (2*(n:ℝ))*(69*l))^2 := by
    rw [mul_pow (Real.sqrt _) (69*(l:ℝ)),Real.sq_sqrt (by positivity)]
    exact_mod_cast hnum
  have hlt : 800*(p:ℝ) < Real.sqrt (2*(n:ℝ))*(69*l) := by
    by_contra! hge
    have hcmp := mul_self_le_mul_self (show 0 ≤ Real.sqrt (2*(n:ℝ))*(69*l) by positivity) hge
    nlinarith
  have small : (p:ℝ) < Real.sqrt (2*n)*((69*l)/800) := by linarith
  exact small.trans_le (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))

private def certificate (n : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => test n w && certificate (n+1) ws

private theorem sound (ws : List ℕ) (n : ℕ) (h : certificate n ws = true)
    {x : ℕ} (lo : n≤x) (hi : x<n+ws.length) : Conclusion x := by
  induction ws generalizing n with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [certificate,Bool.and_eq_true] at h
    by_cases e : x=n
    · subst x; exact witness h.1
    · apply ih (n+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

set_option maxRecDepth 8192 in
private theorem block0 {x : ℕ} (lo : 7≤x) (hi : x<39) :
    Conclusion x := sound [5,2,3,2,7,3,7,2,3,2,7,3,13,2,3,5,7,3,7,2,5,5,13,7,13,5,5,2,7,3,7,5] 7 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block1 {x : ℕ} (lo : 39≤x) (hi : x<71) :
    Conclusion x := sound [3,2,13,3,31,2,3,17,7,3,13,2,11,5,7,7,13,2,5,11,13,7,19,5,5,2,7,3,7,11,3,2] 39 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block2 {x : ℕ} (lo : 71≤x) (hi : x<103) :
    Conclusion x := sound [13,13,7,17,5,2,7,3,19,5,3,11,31,3,13,2,17,5,19,19,13,5,5,17,7,7,31,5,3,2,13,3] 71 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block3 {x : ℕ} (lo : 103≤x) (hi : x<135) :
    Conclusion x := sound [7,2,3,2,7,3,31,2,3,23,61,7,13,17,11,5,13,19,19,5,17,29,13,7,31,11,3,11,19,3,7,2] 103 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block4 {x : ℕ} (lo : 135≤x) (hi : x<167) :
    Conclusion x := sound [5,29,31,13,13,5,11,41,7,3,7,17,11,5,19,7,13,11,5,2,19,13,7,5,23,2,13,3,37,17,3,29] 135 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block5 {x : ℕ} (lo : 167≤x) (hi : x<199) :
    Conclusion x := sound [31,3,13,2,23,5,7,13,19,2,5,11,13,7,19,5,11,23,7,3,7,5,11,5,43,43,31,2,3,2,31,13] 167 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block6 {x : ℕ} (lo : 199≤x) (hi : x<231) :
    Conclusion x := sound [43,17,11,5,31,13,7,17,17,53,19,7,13,11,17,29,19,13,7,11,23,5,31,43,61,17,3,2,31,3,79,2] 199 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block7 {x : ℕ} (lo : 231≤x) (hi : x<263) :
    Conclusion x := sound [3,5,7,3,7,2,5,23,13,37,31,5,71,17,7,3,37,5,23,11,13,13,31,2,17,29,7,13,19,2,11,11] 231 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block8 {x : ℕ} (lo : 263≤x) (hi : x<295) :
    Conclusion x := sound [7,7,43,2,5,23,13,7,43,5,5,2,7,3,7,41,3,2,13,13,127,17,23,23,7,3,19,11,23,11,61,7] 263 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block9 {x : ℕ} (lo : 295≤x) (hi : x<327) :
    Conclusion x := sound [13,29,17,71,19,19,31,5,11,17,13,13,31,23,3,2,43,3,37,2,3,17,37,31,13,41,11,5,31,7,13,17] 295 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block10 {x : ℕ} (lo : 327≤x) (hi : x<359) :
    Conclusion x := sound [11,11,19,19,19,11,17,2,19,37,31,11,29,5,61,3,7,53,29,17,37,43,19,2,3,11,7,3,19,2,11,5] 327 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block11 {x : ℕ} (lo : 359≤x) (hi : x<391) :
    Conclusion x := sound [43,7,13,41,5,17,19,7,31,11,11,2,13,13,7,29,23,2,67,3,31,11,3,53,37,3,13,2,71,5,31,37] 359 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block12 {x : ℕ} (lo : 391≤x) (hi : x<423) :
    Conclusion x := sound [19,5,5,23,7,7,61,23,3,11,19,43,7,23,5,17,61,13,13,5,11,23,31,3,7,17,17,11,31,19,13,11] 391 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block13 {x : ℕ} (lo : 423≤x) (hi : x<455) :
    Conclusion x := sound [41,59,7,3,7,41,11,5,13,151,67,17,5,2,7,3,19,5,3,11,61,3,13,2,17,5,19,79,13,5,5,17] 423 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block14 {x : ℕ} (lo : 455≤x) (hi : x<487) :
    Conclusion x := sound [7,73,151,5,3,2,19,3,151,2,3,17,37,103,31,5,29,53,7,7,13,17,11,11,13,31,19,11,5,59,7,19] 455 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block15 {x : ℕ} (lo : 487≤x) (hi : x<519) :
    Conclusion x := sound [157,11,3,17,13,181,7,47,5,59,7,73,43,5,3,23,61,3,19,2,17,101,61,31,13,5,11,29,7,13,31,83] 487 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block16 {x : ℕ} (lo : 519≤x) (hi : x<551) :
    Conclusion x := sound [29,11,43,61,151,17,17,47,37,43,43,107,11,5,31,7,13,17,71,41,19,19,79,11,101,2,43,13,61,23,29,47] 519 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block17 {x : ℕ} (lo : 551≤x) (hi : x<583) :
    Conclusion x := sound [43,3,67,17,47,29,37,151,13,2,41,83,7,73,43,2,5,23,79,31,31,41,5,2,13,43,31,5,23,17,13,3] 551 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block18 {x : ℕ} (lo : 583≤x) (hi : x<615) :
    Conclusion x := sound [37,47,17,23,31,13,13,2,23,11,7,13,19,2,5,11,43,7,31,23,5,2,13,7,7,5,11,2,43,3,7,23] 583 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block19 {x : ℕ} (lo : 615≤x) (hi : x<647) :
    Conclusion x := sound [3,2,31,13,13,11,23,5,31,19,7,17,107,41,13,7,13,23,41,29,19,3,7,11,23,11,43,43,31,2,3,23] 615 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block20 {x : ℕ} (lo : 647≤x) (hi : x<679) :
    Conclusion x := sound [7,3,43,2,11,5,7,19,37,2,5,41,19,7,31,11,11,23,13,13,7,5,23,29,13,43,61,83,3,17,211,3] 647 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block21 {x : ℕ} (lo : 679≤x) (hi : x<711) :
    Conclusion x := sound [61,2,29,5,37,13,43,17,5,23,13,19,19,5,17,17,79,3,37,11,41,5,19,13,31,29,5,17,67,13,19,5] 679 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block22 {x : ℕ} (lo : 711≤x) (hi : x<743) :
    Conclusion x := sound [29,11,31,3,43,29,17,5,43,19,13,11,5,17,73,13,97,23,11,2,13,73,7,47,17,2,37,3,13,11,3,5] 711 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block23 {x : ℕ} (lo : 743≤x) (hi : x<775) :
    Conclusion x := sound [67,13,7,47,5,5,73,37,19,5,71,2,73,3,31,41,3,5,61,31,7,23,5,29,7,43,19,47,3,41,157,7] 743 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block24 {x : ℕ} (lo : 775≤x) (hi : x<807) :
    Conclusion x := sound [37,17,101,5,19,109,31,41,41,23,13,13,37,71,71,11,19,3,37,17,113,29,151,13,13,29,29,131,7,103,19,17] 775 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block25 {x : ℕ} (lo : 807≤x) (hi : x<839) :
    Conclusion x := sound [47,11,13,7,43,83,17,23,7,3,7,5,11,5,61,31,37,2,3,2,31,163,79,5,23,11,7,3,103,47,17,41] 807 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block26 {x : ℕ} (lo : 839≤x) (hi : x<871) :
    Conclusion x := sound [19,7,13,11,17,17,19,19,37,5,11,59,13,13,31,17,3,2,31,3,109,2,3,53,67,73,13,23,11,5,13,7] 839 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block27 {x : ℕ} (lo : 871≤x) (hi : x<903) :
    Conclusion x := sound [13,5,11,23,13,67,277,53,3,2,61,3,127,2,3,17,61,73,31,41,29,53,37,7,13,17,11,11,13,19,19,23] 871 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block28 {x : ℕ} (lo : 903≤x) (hi : x<935) :
    Conclusion x := sound [17,47,43,43,31,11,3,29,31,13,7,17,5,47,31,61,151,5,101,23,61,3,43,23,41,5,19,61,79,11,5,29] 903 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block29 {x : ℕ} (lo : 935≤x) (hi : x<967) :
    Conclusion x := sound [7,37,31,5,3,29,13,3,67,2,89,47,7,31,43,2,41,23,67,7,37,47,11,41,13,37,79,5,101,23,13,13] 935 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block30 {x : ℕ} (lo : 967≤x) (hi : x<999) :
    Conclusion x := sound [31,41,3,47,43,3,37,2,23,29,7,151,13,2,11,53,31,7,67,17,5,11,43,31,73,11,17,2,19,7,241,11] 967 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block31 {x : ℕ} (lo : 999≤x) (hi : x<1031) :
    Conclusion x := sound [23,5,19,31,7,29,29,137,97,13,13,41,3,11,37,3,7,2,5,11,43,37,13,5,11,53,7,3,7,41,11,5] 999 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block32 {x : ℕ} (lo : 1031≤x) (hi : x<1063) :
    Conclusion x := sound [19,31,37,29,5,2,61,13,31,5,11,5,61,3,7,53,17,41,103,19,13,71,41,17,7,3,7,23,11,5,31,181] 1031 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block33 {x : ℕ} (lo : 1063≤x) (hi : x<1095) :
    Conclusion x := sound [31,17,5,2,37,43,19,11,23,11,211,7,13,53,17,5,19,67,13,11,71,17,67,19,37,53,3,2,61,3,31,2] 1063 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block34 {x : ℕ} (lo : 1095≤x) (hi : x<1127) :
    Conclusion x := sound [3,17,7,3,31,2,53,113,7,7,13,2,11,11,79,7,19,41,5,59,67,7,97,53,11,2,31,151,7,47,29,2] 1095 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block35 {x : ℕ} (lo : 1127≤x) (hi : x<1159) :
    Conclusion x := sound [37,13,43,11,23,41,31,19,19,23,167,71,43,79,13,23,257,29,37,43,151,23,53,11,43,31,61,53,47,47,7,3] 1127 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block36 {x : ℕ} (lo : 1159≤x) (hi : x<1191) :
    Conclusion x := sound [43,29,11,5,61,37,37,29,5,23,19,31,43,5,227,29,13,3,61,41,71,29,79,61,31,2,137,47,7,13,61,2] 1159 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block37 {x : ℕ} (lo : 1191≤x) (hi : x<1223) :
    Conclusion x := sound [11,11,31,43,43,17,5,41,19,7,31,11,11,17,13,13,7,11,23,41,19,13,277,53,3,83,67,3,19,2,29,5] 1191 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block38 {x : ℕ} (lo : 1223≤x) (hi : x<1255) :
    Conclusion x := sound [7,37,13,2,5,131,79,109,19,23,5,2,43,7,67,11,11,5,19,31,7,29,53,17,31,151,79,17,29,101,31,3] 1223 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block39 {x : ℕ} (lo : 1255≤x) (hi : x<1287) :
    Conclusion x := sound [43,17,41,11,31,19,31,23,41,17,37,19,31,5,11,11,13,163,151,23,17,23,97,151,43,2,3,23,7,3,7,2] 1255 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block40 {x : ℕ} (lo : 1287≤x) (hi : x<1319) :
    Conclusion x := sound [5,5,13,7,13,5,5,2,7,3,7,5,3,2,19,3,151,2,3,47,127,61,13,5,11,5,7,7,13,29,11,41] 1287 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block41 {x : ℕ} (lo : 1319≤x) (hi : x<1351) :
    Conclusion x := sound [43,31,109,23,5,2,37,67,97,23,53,47,31,181,97,17,47,23,31,31,43,11,41,53,67,19,109,83,197,131,61,37] 1319 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block42 {x : ℕ} (lo : 1351≤x) (hi : x<1383) :
    Conclusion x := sound [31,101,47,53,73,37,67,41,41,149,73,31,37,2,59,59,7,31,79,2,11,41,67,37,73,29,5,41,61,37,79,53] 1351 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block43 {x : ℕ} (lo : 1383≤x) (hi : x<1415) :
    Conclusion x := sound [17,53,67,7,61,11,71,5,19,103,67,17,29,47,31,13,73,17,29,11,31,3,79,17,41,41,43,19,13,113,41,17] 1383 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block44 {x : ℕ} (lo : 1415≤x) (hi : x<1447) :
    Conclusion x := sound [97,67,37,5,11,167,13,31,127,29,3,2,61,3,31,2,3,131,7,3,13,2,11,5,13,7,13,5,5,23,7,7] 1415 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block45 {x : ℕ} (lo : 1447≤x) (hi : x<1479) :
    Conclusion x := sound [151,83,3,2,43,73,7,23,5,2,31,13,13,11,11,5,31,13,7,17,17,11,19,31,13,11,107,47,37,3,7,23] 1447 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block46 {x : ℕ} (lo : 1479≤x) (hi : x<1511) :
    Conclusion x := sound [53,5,31,151,61,2,3,2,7,3,43,2,3,83,7,3,37,2,47,23,13,97,31,5,197,23,7,13,37,101,23,11] 1479 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block47 {x : ℕ} (lo : 1511≤x) (hi : x<1543) :
    Conclusion x := sound [13,43,31,53,17,17,7,13,31,17,11,71,31,13,43,17,5,41,31,19,79,11,11,23,37,7,7,23,29,5,19,163] 1511 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block48 {x : ℕ} (lo : 1543≤x) (hi : x<1575) :
    Conclusion x := sound [241,29,23,2,37,3,19,29,3,53,31,3,13,2,71,5,61,19,19,5,5,17,7,7,97,23,3,281,13,43,7,47] 1543 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block49 {x : ℕ} (lo : 1575≤x) (hi : x<1607) :
    Conclusion x := sound [5,17,7,43,31,11,3,101,31,7,37,17,107,5,19,19,103,5,71,53,13,7,31,113,3,11,19,3,7,2,5,29] 1575 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block50 {x : ℕ} (lo : 1607≤x) (hi : x<1639) :
    Conclusion x := sound [7,43,13,2,3,23,7,3,7,2,5,5,19,19,43,401,5,2,13,37,31,5,29,17,79,3,37,17,23,29,31,13] 1607 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block51 {x : ℕ} (lo : 1639≤x) (hi : x<1671) :
    Conclusion x := sound [19,29,23,11,271,13,19,83,11,11,139,7,43,23,17,23,43,19,37,83,41,2,61,3,7,23,3,2,31,43,73,59] 1639 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block52 {x : ℕ} (lo : 1671≤x) (hi : x<1703) :
    Conclusion x := sound [53,53,37,37,19,29,71,11,43,7,13,191,17,29,103,37,61,11,53,17,181,43,31,47,3,2,127,31,43,17,83,23] 1671 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block53 {x : ℕ} (lo : 1703≤x) (hi : x<1735) :
    Conclusion x := sound [7,3,37,53,41,23,13,7,13,101,47,23,7,73,61,53,23,11,13,13,31,83,17,17,7,3,31,47,11,5,181,7] 1703 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block54 {x : ℕ} (lo : 1735≤x) (hi : x<1767) :
    Conclusion x := sound [13,83,5,23,73,61,19,23,11,2,79,7,7,71,29,2,139,151,7,17,23,2,151,13,19,71,29,11,127,127,13,23] 1735 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block55 {x : ℕ} (lo : 1767≤x) (hi : x<1799) :
    Conclusion x := sound [101,5,103,31,13,53,107,53,139,79,157,23,83,2,199,3,7,59,3,2,277,103,13,29,71,5,97,37,7,89,191,101] 1767 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block56 {x : ℕ} (lo : 1799≤x) (hi : x<1831) :
    Conclusion x := sound [13,67,61,53,71,29,19,3,61,71,23,11,79,103,61,47,179,29,7,163,43,131,11,23,127,19,37,53,5,23,19,61] 1799 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block57 {x : ℕ} (lo : 1831≤x) (hi : x<1863) :
    Conclusion x := sound [31,23,47,17,13,13,37,71,29,47,31,73,151,17,23,53,61,13,19,107,29,11,421,67,79,17,11,431,13,7,73,71] 1831 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block58 {x : ℕ} (lo : 1863≤x) (hi : x<1895) :
    Conclusion x := sound [17,2,43,3,7,11,3,2,61,3,7,2,3,2,31,163,139,5,71,53,7,3,103,89,101,53,13,97,61,11,107,47] 1863 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block59 {x : ℕ} (lo : 1895≤x) (hi : x<1927) :
    Conclusion x := sound [7,163,37,5,53,17,13,151,31,2,29,23,7,43,43,2,23,41,37,19,37,149,17,83,13,7,163,5,11,47,79,13] 1895 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block60 {x : ℕ} (lo : 1927≤x) (hi : x<1959) :
    Conclusion x := sound [61,11,23,29,19,31,61,23,59,29,37,31,61,5,11,5,31,37,67,17,41,41,79,19,79,11,41,89,43,67,97,23] 1927 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block61 {x : ℕ} (lo : 1959≤x) (hi : x<1991) :
    Conclusion x := sound [29,47,13,163,31,17,53,17,37,31,19,29,23,11,67,13,43,2,107,53,103,37,31,41,5,17,13,7,127,5,11,2] 1959 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block62 {x : ℕ} (lo : 1991≤x) (hi : x<2023) :
    Conclusion x := sound [13,3,7,23,3,2,67,3,13,2,3,5,97,13,7,17,5,5,31,61,19,71,17,2,13,7,67,11,71,5,19,3] 1991 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block63 {x : ℕ} (lo : 2023≤x) (hi : x<2055) :
    Conclusion x := sound [7,23,29,113,127,13,151,17,53,11,7,3,19,17,107,23,43,7,13,23,41,23,19,67,37,11,173,17,13,193,37,29] 2023 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block64 {x : ℕ} (lo : 2055≤x) (hi : x<2087) :
    Conclusion x := sound [29,29,31,3,31,11,23,563,37,13,67,2,71,101,31,37,19,5,11,29,7,7,61,5,11,41,19,103,31,2,3,2] 2055 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block65 {x : ℕ} (lo : 2087≤x) (hi : x<2119) :
    Conclusion x := sound [157,13,73,5,23,173,7,3,43,17,17,23,13,7,13,53,41,59,7,13,97,11,23,11,31,13,31,113,17,53,37,61] 2087 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block66 {x : ℕ} (lo : 2119≤x) (hi : x<2151) :
    Conclusion x := sound [103,5,11,5,151,7,13,107,17,71,181,79,139,11,5,2,7,3,7,131,3,2,13,31,61,83,17,17,7,3,13,101] 2119 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block67 {x : ℕ} (lo : 2151≤x) (hi : x<2183) :
    Conclusion x := sound [11,5,157,13,67,29,5,11,79,31,19,41,431,89,79,7,37,53,71,5,43,151,31,17,47,23,37,13,43,47,41,11] 2151 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block68 {x : ℕ} (lo : 2183≤x) (hi : x<2215) :
    Conclusion x := sound [31,43,97,29,101,53,79,31,13,41,191,29,43,43,181,23,71,11,73,151,67,47,3,23,67,3,31,2,59,5,61,37] 2183 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block69 {x : ℕ} (lo : 2215≤x) (hi : x<2247) :
    Conclusion x := sound [37,59,5,83,79,61,19,113,17,23,13,7,67,83,23,5,79,73,151,53,107,17,31,613,103,2,3,53,31,19,7,47] 2215 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block70 {x : ℕ} (lo : 2247≤x) (hi : x<2279) :
    Conclusion x := sound [5,23,109,19,31,23,17,17,13,7,37,281,23,5,151,13,127,89,23,23,31,13,19,2,3,11,37,19,7,17,5,5] 2247 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block71 {x : ℕ} (lo : 2279≤x) (hi : x<2311) :
    Conclusion x := sound [73,7,13,71,11,2,13,109,7,11,23,2,19,3,181,29,3,23,61,43,13,17,89,5,7,19,37,17,41,83,43,19] 2279 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block72 {x : ℕ} (lo : 2311≤x) (hi : x<2343) :
    Conclusion x := sound [31,23,71,17,19,37,31,11,23,59,13,13,181,29,17,23,31,31,19,11,59,23,61,19,43,2,5,23,43,67,31,5] 2311 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block73 {x : ℕ} (lo : 2343≤x) (hi : x<2375) :
    Conclusion x := sound [5,2,7,3,37,5,3,149,43,3,151,2,17,59,61,13,13,11,11,11,31,7,19,17,11,11,13,7,103,11,17,2] 2343 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block74 {x : ℕ} (lo : 2375≤x) (hi : x<2407) :
    Conclusion x := sound [19,3,7,11,3,2,31,43,7,17,5,2,7,3,79,5,3,23,151,3,109,2,41,53,19,79,151,5,71,17,7,67] 2375 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block75 {x : ℕ} (lo : 2407≤x) (hi : x<2439) :
    Conclusion x := sound [31,5,29,71,13,31,127,2,23,53,7,43,139,2,83,23,127,7,43,17,11,23,13,19,43,5,41,107,13,19,67,11] 2407 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block76 {x : ℕ} (lo : 2439≤x) (hi : x<2471) :
    Conclusion x := sound [3,179,19,3,61,2,23,29,31,13,73,5,53,53,7,7,19,173,11,41,19,7,79,41,5,47,67,37,127,5,53,2] 2439 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block77 {x : ℕ} (lo : 2471≤x) (hi : x<2503) :
    Conclusion x := sound [61,3,331,29,3,137,67,31,43,71,23,101,61,19,19,23,71,53,43,7,103,71,47,29,37,127,61,41,23,59,43,73] 2471 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block78 {x : ℕ} (lo : 2503≤x) (hi : x<2535) :
    Conclusion x := sound [37,23,47,17,127,43,43,17,173,5,37,19,43,47,41,71,61,37,19,71,167,137,67,3,151,41,89,5,181,43,61,29] 2503 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block79 {x : ℕ} (lo : 2535≤x) (hi : x<2567) :
    Conclusion x := sound [5,149,7,61,19,5,3,53,67,3,7,2,5,5,73,67,163,53,5,2,79,67,37,71,101,29,19,43,97,83,107,47] 2535 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block80 {x : ℕ} (lo : 2567≤x) (hi : x<2599) :
    Conclusion x := sound [127,13,103,11,23,11,127,67,19,17,101,53,31,19,79,53,107,17,7,73,31,23,59,59,43,163,127,59,53,47,67,61] 2567 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block81 {x : ℕ} (lo : 2599≤x) (hi : x<2631) :
    Conclusion x := sound [61,5,59,23,61,7,13,29,191,53,79,31,61,11,5,29,7,37,61,101,3,167,13,73,67,17,47,17,7,43,79,41] 2599 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block82 {x : ℕ} (lo : 2631≤x) (hi : x<2663) :
    Conclusion x := sound [41,41,157,7,43,29,47,11,19,97,331,11,311,53,13,7,31,53,29,17,43,3,7,17,23,173,37,13,13,2,3,23] 2631 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block83 {x : ℕ} (lo : 2663≤x) (hi : x<2695) :
    Conclusion x := sound [31,43,7,17,5,5,61,7,13,41,11,2,13,7,7,11,71,2,19,3,7,47,3,2,67,3,19,2,3,11,7,3] 2663 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block84 {x : ℕ} (lo : 2695≤x) (hi : x<2727) :
    Conclusion x := sound [13,2,11,5,13,7,13,5,5,23,7,7,61,11,3,2,19,61,7,53,5,2,61,43,13,5,11,5,31,3,7,47] 2695 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block85 {x : ℕ} (lo : 2727≤x) (hi : x<2759) :
    Conclusion x := sound [41,11,73,19,19,11,71,29,7,3,31,41,11,5,13,163,61,17,5,29,7,43,19,47,3,23,67,7,37,23,47,5] 2727 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block86 {x : ℕ} (lo : 2759≤x) (hi : x<2791) :
    Conclusion x := sound [19,37,31,71,71,17,13,13,37,281,29,11,19,3,61,23,23,29,67,13,13,41,53,53,7,37,19,17,11,293,13,7] 2759 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block87 {x : ℕ} (lo : 2791≤x) (hi : x<2823) :
    Conclusion x := sound [43,53,5,2,7,3,7,11,3,2,61,181,367,47,29,107,31,73,43,5,23,11,127,19,19,113,17,101,19,67,31,11] 2791 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block88 {x : ℕ} (lo : 2823≤x) (hi : x<2855) :
    Conclusion x := sound [131,17,37,13,31,5,29,71,13,61,277,23,3,59,61,3,163,2,113,5,67,79,13,29,5,101,13,61,103,5,101,2] 2823 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block89 {x : ℕ} (lo : 2855≤x) (hi : x<2887) :
    Conclusion x := sound [103,3,61,11,3,29,19,13,157,23,23,197,31,223,19,5,83,41,31,7,43,17,41,101,19,19,199,11,5,17,43,43] 2855 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block90 {x : ℕ} (lo : 2887≤x) (hi : x<2919) :
    Conclusion x := sound [31,5,29,89,13,3,61,17,59,53,61,61,103,2,101,281,7,103,157,2,11,71,31,79,61,113,5,29,13,19,151,5] 2887 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block91 {x : ℕ} (lo : 2919≤x) (hi : x<2951) :
    Conclusion x := sound [83,17,19,3,127,23,29,47,31,13,43,17,23,191,7,19,19,17,101,41,31,7,109,41,107,29,19,109,241,5,23,59] 2919 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block92 {x : ℕ} (lo : 2951≤x) (hi : x<2983) :
    Conclusion x := sound [13,181,67,23,3,53,181,3,43,2,59,5,7,19,199,2,5,41,31,97,139,281,47,149,37,37,61,11,23,137,19,43] 2951 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block93 {x : ℕ} (lo : 2983≤x) (hi : x<3001) :
    Conclusion x := sound [67,29,17,17,151,31,73,11,29,113,31,13,43,47,41,41,43,19] 2983 (by decide +kernel) lo hi

theorem finite_bound : OMA.R_oeis_a261628_R1.H1 := by
  intro n hn hmax
  by_cases h1511 : n < 1511
  · by_cases h743 : n < 743
    · by_cases h359 : n < 359
      · by_cases h167 : n < 167
        · by_cases h71 : n < 71
          · by_cases h39 : n < 39
            · exact block0 (by omega) (by omega)
            · exact block1 (by omega) (by omega)
          · by_cases h103 : n < 103
            · exact block2 (by omega) (by omega)
            · by_cases h135 : n < 135
              · exact block3 (by omega) (by omega)
              · exact block4 (by omega) (by omega)
        · by_cases h263 : n < 263
          · by_cases h199 : n < 199
            · exact block5 (by omega) (by omega)
            · by_cases h231 : n < 231
              · exact block6 (by omega) (by omega)
              · exact block7 (by omega) (by omega)
          · by_cases h295 : n < 295
            · exact block8 (by omega) (by omega)
            · by_cases h327 : n < 327
              · exact block9 (by omega) (by omega)
              · exact block10 (by omega) (by omega)
      · by_cases h551 : n < 551
        · by_cases h455 : n < 455
          · by_cases h391 : n < 391
            · exact block11 (by omega) (by omega)
            · by_cases h423 : n < 423
              · exact block12 (by omega) (by omega)
              · exact block13 (by omega) (by omega)
          · by_cases h487 : n < 487
            · exact block14 (by omega) (by omega)
            · by_cases h519 : n < 519
              · exact block15 (by omega) (by omega)
              · exact block16 (by omega) (by omega)
        · by_cases h647 : n < 647
          · by_cases h583 : n < 583
            · exact block17 (by omega) (by omega)
            · by_cases h615 : n < 615
              · exact block18 (by omega) (by omega)
              · exact block19 (by omega) (by omega)
          · by_cases h679 : n < 679
            · exact block20 (by omega) (by omega)
            · by_cases h711 : n < 711
              · exact block21 (by omega) (by omega)
              · exact block22 (by omega) (by omega)
    · by_cases h1127 : n < 1127
      · by_cases h935 : n < 935
        · by_cases h839 : n < 839
          · by_cases h775 : n < 775
            · exact block23 (by omega) (by omega)
            · by_cases h807 : n < 807
              · exact block24 (by omega) (by omega)
              · exact block25 (by omega) (by omega)
          · by_cases h871 : n < 871
            · exact block26 (by omega) (by omega)
            · by_cases h903 : n < 903
              · exact block27 (by omega) (by omega)
              · exact block28 (by omega) (by omega)
        · by_cases h1031 : n < 1031
          · by_cases h967 : n < 967
            · exact block29 (by omega) (by omega)
            · by_cases h999 : n < 999
              · exact block30 (by omega) (by omega)
              · exact block31 (by omega) (by omega)
          · by_cases h1063 : n < 1063
            · exact block32 (by omega) (by omega)
            · by_cases h1095 : n < 1095
              · exact block33 (by omega) (by omega)
              · exact block34 (by omega) (by omega)
      · by_cases h1319 : n < 1319
        · by_cases h1223 : n < 1223
          · by_cases h1159 : n < 1159
            · exact block35 (by omega) (by omega)
            · by_cases h1191 : n < 1191
              · exact block36 (by omega) (by omega)
              · exact block37 (by omega) (by omega)
          · by_cases h1255 : n < 1255
            · exact block38 (by omega) (by omega)
            · by_cases h1287 : n < 1287
              · exact block39 (by omega) (by omega)
              · exact block40 (by omega) (by omega)
        · by_cases h1415 : n < 1415
          · by_cases h1351 : n < 1351
            · exact block41 (by omega) (by omega)
            · by_cases h1383 : n < 1383
              · exact block42 (by omega) (by omega)
              · exact block43 (by omega) (by omega)
          · by_cases h1447 : n < 1447
            · exact block44 (by omega) (by omega)
            · by_cases h1479 : n < 1479
              · exact block45 (by omega) (by omega)
              · exact block46 (by omega) (by omega)
  · by_cases h2247 : n < 2247
    · by_cases h1863 : n < 1863
      · by_cases h1671 : n < 1671
        · by_cases h1575 : n < 1575
          · by_cases h1543 : n < 1543
            · exact block47 (by omega) (by omega)
            · exact block48 (by omega) (by omega)
          · by_cases h1607 : n < 1607
            · exact block49 (by omega) (by omega)
            · by_cases h1639 : n < 1639
              · exact block50 (by omega) (by omega)
              · exact block51 (by omega) (by omega)
        · by_cases h1767 : n < 1767
          · by_cases h1703 : n < 1703
            · exact block52 (by omega) (by omega)
            · by_cases h1735 : n < 1735
              · exact block53 (by omega) (by omega)
              · exact block54 (by omega) (by omega)
          · by_cases h1799 : n < 1799
            · exact block55 (by omega) (by omega)
            · by_cases h1831 : n < 1831
              · exact block56 (by omega) (by omega)
              · exact block57 (by omega) (by omega)
      · by_cases h2055 : n < 2055
        · by_cases h1959 : n < 1959
          · by_cases h1895 : n < 1895
            · exact block58 (by omega) (by omega)
            · by_cases h1927 : n < 1927
              · exact block59 (by omega) (by omega)
              · exact block60 (by omega) (by omega)
          · by_cases h1991 : n < 1991
            · exact block61 (by omega) (by omega)
            · by_cases h2023 : n < 2023
              · exact block62 (by omega) (by omega)
              · exact block63 (by omega) (by omega)
        · by_cases h2151 : n < 2151
          · by_cases h2087 : n < 2087
            · exact block64 (by omega) (by omega)
            · by_cases h2119 : n < 2119
              · exact block65 (by omega) (by omega)
              · exact block66 (by omega) (by omega)
          · by_cases h2183 : n < 2183
            · exact block67 (by omega) (by omega)
            · by_cases h2215 : n < 2215
              · exact block68 (by omega) (by omega)
              · exact block69 (by omega) (by omega)
    · by_cases h2631 : n < 2631
      · by_cases h2439 : n < 2439
        · by_cases h2343 : n < 2343
          · by_cases h2279 : n < 2279
            · exact block70 (by omega) (by omega)
            · by_cases h2311 : n < 2311
              · exact block71 (by omega) (by omega)
              · exact block72 (by omega) (by omega)
          · by_cases h2375 : n < 2375
            · exact block73 (by omega) (by omega)
            · by_cases h2407 : n < 2407
              · exact block74 (by omega) (by omega)
              · exact block75 (by omega) (by omega)
        · by_cases h2535 : n < 2535
          · by_cases h2471 : n < 2471
            · exact block76 (by omega) (by omega)
            · by_cases h2503 : n < 2503
              · exact block77 (by omega) (by omega)
              · exact block78 (by omega) (by omega)
          · by_cases h2567 : n < 2567
            · exact block79 (by omega) (by omega)
            · by_cases h2599 : n < 2599
              · exact block80 (by omega) (by omega)
              · exact block81 (by omega) (by omega)
      · by_cases h2823 : n < 2823
        · by_cases h2727 : n < 2727
          · by_cases h2663 : n < 2663
            · exact block82 (by omega) (by omega)
            · by_cases h2695 : n < 2695
              · exact block83 (by omega) (by omega)
              · exact block84 (by omega) (by omega)
          · by_cases h2759 : n < 2759
            · exact block85 (by omega) (by omega)
            · by_cases h2791 : n < 2791
              · exact block86 (by omega) (by omega)
              · exact block87 (by omega) (by omega)
        · by_cases h2919 : n < 2919
          · by_cases h2855 : n < 2855
            · exact block88 (by omega) (by omega)
            · by_cases h2887 : n < 2887
              · exact block89 (by omega) (by omega)
              · exact block90 (by omega) (by omega)
          · by_cases h2951 : n < 2951
            · exact block91 (by omega) (by omega)
            · by_cases h2983 : n < 2983
              · exact block92 (by omega) (by omega)
              · exact block93 (by omega) (by omega)
end A261628Finite

theorem OMA.solution : OMA.R_oeis_a261628_R1.H1 := A261628Finite.finite_bound
