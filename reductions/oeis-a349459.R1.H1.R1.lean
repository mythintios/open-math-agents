import OMAReductions.R_oeis_a349459_R1

/-! A prime congruent to five modulo eight, in a short explicit interval,
is a good modulus uniformly in both square indices. The two remaining
one-sided estimates follow from Corollary 1.7 of Bennett, Martin, O'Bryant,
and Rechnitzer, Explicit bounds for primes in arithmetic progressions. -/
namespace OMA.R_oeis_a349459_R1_H1_R1

open OMA.S_oeis_a349459

private def primesFive (t : ℕ) : Finset ℕ :=
  (Finset.range (t+1)).filter fun p => p.Prime ∧ p%8=5

private noncomputable def thetaFive (t : ℕ) : ℝ := ∑ p ∈ primesFive t, Real.log p

def H1 : Prop := ∀ t : ℕ, 6600 ≤ t → (t : ℝ)/5 < thetaFive t
def H2 : Prop := ∀ t : ℕ, 6600 ≤ t → thetaFive t < 3*(t : ℝ)/10

theorem bounds_of_bmor
    (estimate : ∀ t : ℕ, 1000 ≤ t →
      |thetaFive t - (t:ℝ)/4| < (2/5 : ℝ)*(t:ℝ)/Real.log t) : H1 ∧ H2 := by
  have bounds (t : ℕ) (ht : 6600 ≤ t) :
      (t:ℝ)/5 < thetaFive t ∧ thetaFive t < 3*(t:ℝ)/10 := by
    have ht' : (6600:ℝ) ≤ t := by exact_mod_cast ht
    have hlog : 8 < Real.log t := by
      apply (Real.lt_log_iff_exp_lt (by positivity)).2
      have h := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : (8:ℕ) ≠ 0)
      calc
        Real.exp 8 = (Real.exp 1)^8 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (3:ℝ)^8 := h
        _ < (t:ℝ) := by norm_num; linarith
    have herr : (2/5:ℝ)*(t:ℝ)/Real.log t < (t:ℝ)/20 := by
      apply (div_lt_iff₀ (by linarith)).2
      nlinarith [mul_pos (show (0:ℝ) < t by linarith) (sub_pos.mpr hlog)]
    obtain ⟨hl,hu⟩ := abs_lt.mp (estimate t (by omega))
    constructor <;> linarith
  exact ⟨fun t ht => (bounds t ht).1,fun t ht => (bounds t ht).2⟩

private theorem sq_res (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  have h := Nat.mod_lt a (by decide : 0 < 8)
  rw [Nat.pow_mod]
  interval_cases a%8 <;> decide

theorem good_of_five {n p : ℕ} (hp : p.Prime) (hr : p%8=5)
    (hbig : 2*n<p) (hwindow : 2*n^2<3*p) : IsGoodPrime n p := by
  refine ⟨hp,hbig,?_⟩
  intro a b ha hab hbn hd
  obtain ⟨k,hk⟩ := hd
  have h1 : 1 ≤ a^2 := Nat.one_le_pow _ _ ha
  have h2 : 1 ≤ b^2 := Nat.one_le_pow _ _ (by omega)
  have hu : a^2+b^2 ≤ 2*n^2 := by
    have h₁ := Nat.pow_le_pow_left (hab.le.trans hbn) 2
    have h₂ := Nat.pow_le_pow_left hbn 2
    omega
  have hsmall : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  have sa := sq_res a
  have sb := sq_res b
  interval_cases k <;> (try simp only [Nat.mul_zero, Nat.mul_one] at hk) <;> omega

private theorem range_cert {a b n p : ℕ} (han : a≤n) (hnb : n≤b)
    (hp : p.Prime) (hr : p%8=5) (hbig : 2*b<p) (hw : 2*b^2<3*p) (he : p<(a+1)^2) :
    ∃ p < (n+1)^2, IsGoodPrime n p := by
  have hu := Nat.pow_le_pow_left hnb 2
  exact ⟨p,he.trans_le (Nat.pow_le_pow_left (by omega) 2),good_of_five hp hr (by omega) (by omega)⟩

theorem small {n : ℕ} (hn : 2 ≤ n) (hu : n < 100) :
    ∃ p < (n+1)^2, IsGoodPrime n p := by
  by_cases cut2 : n ≤ 2
  · exact range_cert (a := 2) (b := 2) (p := 5) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut4 : n ≤ 4
  · exact range_cert (a := 3) (b := 4) (p := 13) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut6 : n ≤ 6
  · exact range_cert (a := 5) (b := 6) (p := 29) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut9 : n ≤ 9
  · exact range_cert (a := 7) (b := 9) (p := 61) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut12 : n ≤ 12
  · exact range_cert (a := 10) (b := 12) (p := 109) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut16 : n ≤ 16
  · exact range_cert (a := 13) (b := 16) (p := 181) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut21 : n ≤ 21
  · exact range_cert (a := 17) (b := 21) (p := 317) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut27 : n ≤ 27
  · exact range_cert (a := 22) (b := 27) (p := 509) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut35 : n ≤ 35
  · exact range_cert (a := 28) (b := 35) (p := 829) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut44 : n ≤ 44
  · exact range_cert (a := 36) (b := 44) (p := 1301) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut55 : n ≤ 55
  · exact range_cert (a := 45) (b := 55) (p := 2069) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut69 : n ≤ 69
  · exact range_cert (a := 56) (b := 69) (p := 3229) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  by_cases cut86 : n ≤ 86
  · exact range_cert (a := 70) (b := 86) (p := 5021) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  exact range_cert (a := 87) (b := 99) (p := 7741) (by omega) (by omega) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem prime_between {x y : ℕ} (hxy : x ≤ y) (ht : thetaFive x < thetaFive y) :
    ∃ p, x<p ∧ p≤y ∧ p.Prime ∧ p%8=5 := by
  by_contra! hn
  have he : primesFive x = primesFive y := by
    ext p
    simp only [primesFive,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨h,hp,hr⟩
      exact ⟨by omega,hp,hr⟩
    · rintro ⟨h,hp,hr⟩
      exact ⟨by by_contra! h'; exact hn p (by omega) (by omega) hp hr,hp,hr⟩
  exact ht.ne (by unfold thetaFive; rw [he])

theorem all_sizes (lower : H1) (upper : H2) {n : ℕ} (hn : 2 ≤ n) :
    ∃ p < (n+1)^2, IsGoodPrime n p := by
  by_cases hs : n < 100
  · exact small hn hs
  let y := n^2
  let x := 2*y/3
  have hy : 10000 ≤ y := by dsimp [y]; nlinarith
  have hx : 6600 ≤ x := by dsimp [x]; omega
  have hf : 3*x ≤ 2*y := by dsimp [x]; omega
  have hreal : 3*(x:ℝ) ≤ 2*(y:ℝ) := by exact_mod_cast hf
  have hlt : thetaFive x < thetaFive y := by
    have hh := upper x hx
    have hl := lower y (by omega)
    linarith
  obtain ⟨p,hpX,hpY,hp,hr⟩ := prime_between (show x≤y by omega) hlt
  have hw : 2*n^2 < 3*p := by change 2*y < 3*p; dsimp [x] at hpX; omega
  have hb : 2*n < p := by nlinarith [Nat.mul_le_mul_left n (by omega : 3 ≤ n)]
  exact ⟨p,by dsimp [y] at hpY; nlinarith, good_of_five hp hr hb hw⟩

theorem main : H1 → H2 → OMA.R_oeis_a349459_R1.H1 := by
  intro lower upper n p hn _ hnp _ _
  obtain ⟨q,hq,hgood⟩ := all_sizes lower upper hn
  exact ⟨q,hq.trans_le (Nat.pow_le_pow_left (by omega) 2),hgood⟩

end OMA.R_oeis_a349459_R1_H1_R1
