import OMAStatements.S_oeis_a275122
import Mathlib.Tactic

namespace OMA.S_oeis_a275122

/-- The third layer has 25 odd entries. -/
theorem third_layer_odd_count : (oddCells 3).length = 25 := by
  decide

/-- No finite hexaflake stage has 25 tiles. -/
theorem third_layer_not_hexaflake : ¬ formsHexaflake (oddCells 3) := by
  intro h
  obtain ⟨depth, matchCells, _⟩ := h
  have hcard : 25 = 7 ^ depth := by
    simpa only [Fintype.card_fin, third_layer_odd_count] using
      Fintype.card_congr matchCells
  cases depth with
  | zero => simp only [Nat.pow_zero] at hcard
            omega
  | succ depth =>
    rw [Nat.pow_succ] at hcard
    omega

/-- The conjecture is false at k = 2, which selects layer 3. -/
theorem disproof : ¬ (∀ k : ℕ, formsHexaflake (oddCells (2 ^ k - 1))) := by
  intro h
  exact third_layer_not_hexaflake (h 2)

end OMA.S_oeis_a275122


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a275122.main) :=
  OMA.S_oeis_a275122.disproof
