import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1

open Finset

private theorem pair_sum (f : ℕ → ℤ) (s : ℕ) :
    ∑ k ∈ range (2 * s), f k = ∑ j ∈ range s, (f (2*j) + f (2*j+1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    abel

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro paired p hp ho a b he
  obtain ⟨m, rfl⟩ := ho
  have hm : 1 ≤ m := by have := hp.two_le; omega
  apply paired m hm hp a b
  convert he using 1
  rw [show 2*m+1+1 = 2*(m+1) by omega, pair_sum]
  apply sum_congr rfl
  intro j hj
  rw [add_mul]
  simp only [show (2*j)/2 = j by omega, show (2*j+1)/2 = j by omega,
    show 2*m+1-(2*j+1) = 2*m-2*j by omega]
