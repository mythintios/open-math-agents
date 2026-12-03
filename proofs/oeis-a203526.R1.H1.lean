import OMAReductions.R_oeis_a203526_R1

/-! Certified values for the zero-indexed prime sequence needed in the products. -/

open OMA.S_oeis_a203526

private def primeAt (i : ℕ) : ℕ :=
  (#[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
      97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
      191,193,197,199,211,223,227,229,233] : Array ℕ)[i]?.getD 0

private theorem table_correct (i : ℕ) (hi : i ≤ 50) : f i = primeAt i := by
  have checks : ∀ j : Fin 51, (primeAt j.val).Prime ∧
      Nat.count Nat.Prime (primeAt j.val) = j.val := by decide +kernel
  obtain ⟨hp, hc⟩ := checks ⟨i, by omega⟩
  change Nat.count Nat.Prime (primeAt i) = i at hc
  simpa only [f, hc] using Nat.nth_count hp

private def numerator (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (primeAt k + primeAt j)

private theorem numerator_correct (n : ℕ) (hn : n ≤ 50) : v n = numerator n := by
  unfold v numerator
  apply Finset.prod_congr rfl
  intro k hk
  have hk' := (Finset.mem_Icc.mp hk).2.trans hn
  apply Finset.prod_congr rfl
  intro j hj
  rw [table_correct k hk', table_correct j ((Finset.mem_Ico.mp hj).2.le.trans hk')]

set_option maxRecDepth 8192 in
private theorem finite_products : ∀ j : Fin 51, d j.val ∣ numerator j.val := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n _ hn
  rw [numerator_correct n hn]
  exact finite_products ⟨n, by omega⟩
