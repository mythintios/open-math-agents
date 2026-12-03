import OMAReductions.R_oeis_a059958_R1

open OMA.S_oeis_a059958

private def pairCount (m : ℕ) : ℕ := m.primeFactors.card + (m + 1).primeFactors.card

private theorem pairCount_eq (m : ℕ) : (m * (m + 1)).primeFactors.card = pairCount m := by
  have h : m.Coprime (m + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)
  rw [h.primeFactors_mul, Finset.card_union_of_disjoint h.disjoint_primeFactors]
  rfl

private theorem minimumMatches {n m : ℕ} (hm : 0 < m) (exactCount : pairCount m = n)
    (smaller : ∀ i : Fin m, 0 < i.val → pairCount i.val < n) : a n = base n - 1 := by
  have ha : m ∈ {j : ℕ | 1 ≤ j ∧ n ≤ (j * (j + 1)).primeFactors.card} :=
    ⟨hm, by rw [pairCount_eq, exactCount]⟩
  have hau : a n ≤ m := Nat.sInf_le ha
  have ham := Nat.sInf_mem ⟨m, ha⟩
  change 1 ≤ a n ∧ n ≤ (a n * (a n + 1)).primeFactors.card at ham
  have hal : m ≤ a n := by
    by_contra! h
    rw [pairCount_eq] at ham
    exact (Nat.not_lt_of_ge ham.2) (smaller ⟨a n, h⟩ ham.1)
  have hb : m + 1 ∈ {b : ℕ | 2 ≤ b ∧ b.primeFactors.card + (b - 1).primeFactors.card = n} := by
    refine ⟨by omega, ?_⟩
    simpa [pairCount, add_comm] using exactCount
  have hbu : base n ≤ m + 1 := Nat.sInf_le hb
  have hbm := Nat.sInf_mem ⟨m + 1, hb⟩
  change 2 ≤ base n ∧ (base n).primeFactors.card + (base n - 1).primeFactors.card = n at hbm
  have hbl : m + 1 ≤ base n := by
    by_contra! h
    have hbpos : 2 ≤ base n := hbm.1
    have hbsub : base n - 1 + 1 = base n := by omega
    have hprev : 0 < base n - 1 := by omega
    have hprevlt : base n - 1 < m := by omega
    have hlt : pairCount (base n - 1) < n := smaller ⟨base n - 1, hprevlt⟩ hprev
    rw [pairCount, hbsub, add_comm, hbm.2] at hlt
    exact (lt_irrefl n) hlt
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a059958_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact minimumMatches (m := 1) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 5) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 14) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 65) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 209) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact minimumMatches (m := 714) (by decide +kernel) (by decide +kernel) (by decide +kernel)
