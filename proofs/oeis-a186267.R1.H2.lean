import OMAReductions.R_oeis_a186267_R1

/-! A multiple of a small divisor can be tested in each of the three periodic phases. -/
namespace PrimeTripleTest
open OMA.S_oeis_a186267

private theorem phase₀ (k : ℕ) (hk : (k + 2) % 3 = 0) : f k = -1 := by simp [f, hk]
private theorem phase₁ (k : ℕ) (hk : (k + 2) % 3 = 1) : f k = 1 := by simp [f, hk]
private theorem phase₂ (k : ℕ) (hk : (k + 2) % 3 = 2) : f k = 5 := by simp [f, hk]

private theorem chooseMultiple (d r : ℕ) (hd : 2 ≤ d) (h3 : ¬ 3 ∣ d) (hr : r < 3) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ 3*d ∧ d ∣ j ∧ j%3 = r := by
  have hm : d % 3 = 1 ∨ d % 3 = 2 := by omega
  by_cases h0 : r = 0
  · exact ⟨3*d, by omega, le_rfl, dvd_mul_left d 3, by omega⟩
  by_cases h1 : d % 3 = r
  · exact ⟨d, by omega, by omega, dvd_rfl, h1⟩
  exact ⟨2*d, by omega, by omega, dvd_mul_left d 2, by omega⟩

theorem recognize : OMA.R_oeis_a186267_R1.H2 := by
  intro t ht hlen test
  have hroot : 1 ≤ Nat.sqrt (t+6) := Nat.le_sqrt.mpr (by omega)
  have block (d j u : ℕ) (hd : 2 ≤ d) (hj : 1 ≤ j) (hlen' : j ≤ 3*Nat.sqrt (t+6))
      (hdj : d ∣ j) (hdu : d ∣ u)
      (he : ((t-j+1 : ℕ) : ℤ) + f (t-j+1) = ((u-j : ℕ) : ℤ)) : False := by
    have hc := test j hj hlen'
    rw [he, Int.natAbs_natCast] at hc
    have hdiv := Nat.dvd_gcd hdj (Nat.dvd_sub hdu hdj)
    rw [hc.gcd_eq_one] at hdiv
    have := Nat.le_of_dvd Nat.zero_lt_one hdiv
    omega
  have ht3 : t % 3 = 2 := by
    by_contra hn
    rcases (show t % 3 = 0 ∨ t % 3 = 1 by omega) with hz | ho
    · apply block 3 3 t (by decide) (by decide) (by omega) dvd_rfl (by omega)
      rw [phase₀ _ (by omega)]
      omega
    · apply block 3 3 (t+2) (by decide) (by decide) (by omega) dvd_rfl (by omega)
      rw [phase₁ _ (by omega)]
      omega
  have criterion (u r : ℕ) (hu : 2 ≤ u) (hub : u ≤ t+6) (hu3 : ¬ 3 ∣ u) (hr : r < 3)
      (he : ∀ j ≤ 3*Nat.sqrt (t+6), j%3 = r →
        ((t-j+1 : ℕ) : ℤ) + f (t-j+1) = ((u-j : ℕ) : ℤ)) : u.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨hu, ?_⟩
    intro d hd hsmall hdu
    have h3 : ¬ 3 ∣ d := fun h => hu3 (dvd_trans h hdu)
    obtain ⟨j, hj, hjd, hdj, hjr⟩ := chooseMultiple d r hd h3 hr
    have hle := Nat.sqrt_le_sqrt hub
    have hjb : j ≤ 3*Nat.sqrt (t+6) := by omega
    exact block d j u hd hj hjb hdj hdu (he j hjb hjr)
  refine ⟨criterion t 2 (by omega) (by omega) (by omega) (by decide) ?_,
    criterion (t+2) 1 (by omega) (by omega) (by omega) (by decide) ?_,
    criterion (t+6) 0 (by omega) (by omega) (by omega) (by decide) ?_⟩
  · intro j hj hr
    rw [phase₀ _ (by omega)]
    omega
  · intro j hj hr
    rw [phase₁ _ (by omega)]
    omega
  · intro j hj hr
    rw [phase₂ _ (by omega)]
    omega

end PrimeTripleTest

theorem OMA.solution : OMA.R_oeis_a186267_R1.H2 := PrimeTripleTest.recognize