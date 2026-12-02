import OMAReductions.R_oeis_a024451_R1

/-!
For F(X) = ∏ (X+p) over the primes below r, let g = F'. Its value at zero
is the unreduced numerator of the prime reciprocal sum. A shift X = rt keeps
all factors prime to r. At an ordinary root of g, the next digit of g(rt) is
an affine function of t over the residue field.
-/

namespace OMA.R_oeis_a024451_R1_H2_R1

open Polynomial

private theorem numerator_dvd_derivative (n : ℕ) :
    OMA.S_oeis_a024451.a n ∣
      (∏ i ∈ Finset.range n, (X + C (Nat.nth Nat.Prime i) : Polynomial ℕ)).derivative.eval 0 := by
  let F (k : ℕ) := ∏ i ∈ Finset.range k, (X + C (Nat.nth Nat.Prime i) : Polynomial ℕ)
  have hf (k : ℕ) : F (k+1) = F k * (X + C (Nat.nth Nat.Prime k)) :=
    Finset.prod_range_succ _ k
  have hp (k : ℕ) := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k).pos
  have hpos (k : ℕ) : 0 < (F k).eval 0 := by
    induction k with
    | zero => simp [F]
    | succ k ih => simpa [hf] using Nat.mul_pos ih (hp k)
  have hsum (k : ℕ) :
      (∑ i ∈ Finset.range k, (1 : ℚ) / (Nat.nth Nat.Prime i : ℚ)) =
        (↑((F k).derivative.eval 0) : ℚ) / (↑((F k).eval 0) : ℚ) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, hf, derivative_mul]
      simp only [derivative_add, derivative_X, derivative_C, add_zero, mul_one,
        eval_add, eval_mul, eval_X, eval_C, zero_add, Nat.cast_add, Nat.cast_mul]
      have h₁ : (↑((F k).eval 0) : ℚ) ≠ 0 := by exact_mod_cast (hpos k).ne'
      have h₂ : (Nat.nth Nat.Prime k : ℚ) ≠ 0 := by exact_mod_cast (hp k).ne'
      field_simp
  unfold OMA.S_oeis_a024451.a
  rw [hsum]
  have h := Rat.num_dvd (↑((F n).derivative.eval 0) : ℤ)
    (show (↑((F n).eval 0) : ℤ) ≠ 0 by exact_mod_cast (hpos n).ne')
  obtain ⟨c, hc⟩ := h
  refine ⟨c.natAbs, ?_⟩
  simpa [F, Rat.divInt_eq_div, Int.natAbs_mul] using congrArg Int.natAbs hc

/-- Read the second base-r digit at an ordinary root using only the first two coefficients. -/
private theorem lift_test (g : Polynomial ℕ) {r : ℕ} (hr : r.Prime)
    (ha : r ∣ g.eval 0) (t : ℕ) :
    r * r ∣ g.eval (r*t) ↔
      ((g.eval 0 / r : ℕ) : ZMod r) + (t : ZMod r) * (g.coeff 1 : ZMod r) = 0 := by
  let x := r*t
  have expand (f : Polynomial ℕ) :
      f.eval x = f.coeff 0 + x * f.divX.eval x := by
    simpa [add_comm, mul_comm] using
      (congrArg (fun h : Polynomial ℕ => h.eval x) (divX_mul_X_add f)).symm
  have h0 : g.coeff 0 = r * (g.eval 0 / r) := by
    exact (coeff_zero_eq_eval_zero g).trans (Nat.mul_div_cancel' ha).symm
  have he : g.eval (r*t) =
      r * (g.eval 0 / r + t * g.coeff 1 + r * (t*t*g.divX.divX.eval x)) := by
    calc
      _ = g.coeff 0 + x * (g.divX.coeff 0 + x * g.divX.divX.eval x) := by
        rw [← expand g.divX]; exact expand g
      _ = _ := by rw [h0, coeff_divX]; dsimp only [x]; ring
  rw [he, Nat.mul_dvd_mul_iff_left hr.pos, ← Nat.dvd_add_iff_left (dvd_mul_right r _),
    ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

/-- A square divisor forces the sum of the high digits into at most n residue classes. -/
theorem carry_window {n r : ℕ} (hr : 0 < r) (hn : 0 < n) (w : ℕ → ℕ)
    (hs : r*r ∣ ∑ i ∈ Finset.range n, w i) :
    ∃ d < n, r ∣ d + ∑ i ∈ Finset.range n, w i / r := by
  let low := ∑ i ∈ Finset.range n, w i % r
  let high := ∑ i ∈ Finset.range n, w i / r
  have hsum : (∑ i ∈ Finset.range n, w i) = low + r*high := by
    dsimp only [low, high]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => (Nat.mod_add_div _ _).symm)
  rw [hsum] at hs
  have hlow : r ∣ low := (Nat.dvd_add_iff_left (dvd_mul_right r high)).mpr
    ((dvd_mul_right r r).trans hs)
  have hlt : low < n*r := by
    calc
      _ < ∑ _i ∈ Finset.range n, r := Finset.sum_lt_sum_of_nonempty
        ⟨0, Finset.mem_range.mpr hn⟩ (fun i _ => Nat.mod_lt (w i) hr)
      _ = _ := by simp
  refine ⟨low/r, (Nat.div_lt_iff_lt_mul hr).mpr hlt, ?_⟩
  apply (Nat.mul_dvd_mul_iff_left hr).mp
  rwa [Nat.mul_add, Nat.mul_div_cancel' hlow]

/-- For the surviving carry classes, two consecutive nonzero shifts cannot both
be critical modulo the square. -/
def H1 : Prop :=
  ∀ r : ℕ, r.Prime → 1000 < r →
    let s := Finset.range (Nat.count Nat.Prime r)
    let F := ∏ i ∈ s, (X + C (Nat.nth Nat.Prime i) : Polynomial ℕ)
    (∀ b ∈ ({1, 2} : Finset ℕ), ∃ d < s.card,
      r ∣ d + ∑ i ∈ s, (b * ∏ j ∈ s.erase i, Nat.nth Nat.Prime j) / r) →
    ¬ (r * r ∣ F.derivative.eval r ∧ r * r ∣ F.derivative.eval (2 * r))

/-- A simple critical point at zero modulo r lifts at a positive shift below r². -/
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → 1000 < r →
    let s := Finset.range (Nat.count Nat.Prime r)
    let F := ∏ i ∈ s, (X + C (Nat.nth Nat.Prime i) : Polynomial ℕ)
    (∀ b ∈ ({1, 2} : Finset ℕ), ∃ d < s.card,
      r ∣ d + ∑ i ∈ s, (b * ∏ j ∈ s.erase i, Nat.nth Nat.Prime j) / r) →
    r ∣ F.derivative.eval 0 → ¬ r ∣ F.derivative.coeff 1 →
      ∃ t : ℕ, 0 < t ∧ t < r ∧ r * r ∣ F.derivative.eval (r * t)

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1.H2 := by
  intro hsing hsimple r hr hgt ha hquot
  let _ : Fact r.Prime := ⟨hr⟩
  let g := (∏ i ∈ Finset.range (Nat.count Nat.Prime r),
    (X + C (Nat.nth Nat.Prime i) : Polynomial ℕ)).derivative
  have hs : r * r ∣ g.eval 0 :=
    ((Nat.dvd_div_iff_mul_dvd ha).mp hquot).trans (numerator_dvd_derivative _)
  let s := Finset.range (Nat.count Nat.Prime r)
  let w (i : ℕ) := ∏ j ∈ s.erase i, Nat.nth Nat.Prime j
  have heval : g.eval 0 = ∑ i ∈ s, w i := by
    simp only [g, derivative_prod_finset, derivative_add, derivative_X, derivative_C,
      add_zero, mul_one, eval_finsetSum, eval_prod, eval_add, eval_X, eval_C, zero_add, s, w]
  have hn := Nat.count_strict_mono Nat.prime_two (show 2 < r by omega)
  have hw (b : ℕ) (_ : b ∈ ({1, 2} : Finset ℕ)) :
      ∃ d < s.card, r ∣ d + ∑ i ∈ s, (b*w i) / r := by
    have hscaled : r*r ∣ ∑ i ∈ s, b * w i := by
      rw [← Finset.mul_sum, ← heval]
      exact dvd_mul_of_dvd_right hs b
    simpa only [s, Finset.card_range] using carry_window hr.pos (by omega :
      0 < Nat.count Nat.Prime r) (fun i => b*w i) hscaled
  have hroot := (dvd_mul_right r r).trans hs
  have hzero : ((g.eval 0 / r : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr ((Nat.dvd_div_iff_mul_dvd hroot).mpr hs)
  have test (t : ℕ) : r * r ∣ g.eval (r*t) ↔
      (t : ZMod r) * (g.coeff 1 : ZMod r) = 0 := by
    rw [lift_test g hr hroot, hzero, zero_add]
  by_cases flat : r ∣ g.coeff 1
  · have hz := (ZMod.natCast_eq_zero_iff _ _).mpr flat
    have allShifts (t : ℕ) := (test t).mpr (by rw [hz, mul_zero])
    apply hsing r hr hgt hw
    change r * r ∣ g.eval r ∧ r * r ∣ g.eval (2*r)
    exact ⟨by simpa only [mul_one] using allShifts 1,
      by simpa only [mul_comm 2 r] using allShifts 2⟩
  · obtain ⟨t, ht, htr, hit⟩ := hsimple r hr hgt hw hroot flat
    rcases mul_eq_zero.mp ((test t).mp hit) with h | h
    · exact htr.not_ge (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff _ _).mp h))
    · exact flat ((ZMod.natCast_eq_zero_iff _ _).mp h)

end OMA.R_oeis_a024451_R1_H2_R1
