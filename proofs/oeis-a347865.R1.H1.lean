import OMAReductions.R_oeis_a347865_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Fintype.Pigeonhole

namespace BinaryQuadraticRepresentation

theorem difference_bound {s : ℕ} (u v : Fin (s+1)) :
    ((u.val : ℤ)-v.val).natAbs ≤ s := by
  have hu := u.isLt
  have hv := v.isLt
  zify
  rw [abs_le]
  constructor <;> omega

theorem small_multiple (p : ℕ) (hp : p.Prime) (r : ZMod p) (hr : r*r = -2) :
    ∃ a b : ℕ, 0 < a^2+2*b^2 ∧ a^2+2*b^2 < 3*p ∧ p ∣ a^2+2*b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  let s := p.sqrt
  let grid (v : Fin (s+1) × Fin (s+1)) : ZMod p := v.1.val + r*v.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s+1) × Fin (s+1)) := by
    simpa [ZMod.card, Fintype.card_prod, s] using Nat.lt_succ_sqrt p
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt grid hcard
  let x : ℤ := (u.1.val : ℤ)-v.1.val
  let y : ℤ := (u.2.val : ℤ)-v.2.val
  have hlin : (x : ZMod p) = -r*(y : ZMod p) := by
    dsimp [x,y,grid] at he ⊢
    push_cast
    linear_combination he
  have hnorm : (p : ℤ) ∣ x^2+2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hlin]
    linear_combination (y : ZMod p)^2 * hr
  have hd : p ∣ x.natAbs^2 + 2*y.natAbs^2 := by
    exact_mod_cast (show (p : ℤ) ∣ (x.natAbs : ℤ)^2 + 2*(y.natAbs : ℤ)^2 by
      simpa only [Int.natCast_natAbs, sq_abs] using hnorm)
  have hs : s^2 < p := by
    have hle : s^2 ≤ p := by simpa [s,pow_two] using Nat.sqrt_le p
    apply lt_of_le_of_ne hle
    intro heq
    exact hp.prime.not_isSquare ⟨s,by simpa [pow_two] using heq.symm⟩
  have hxs := Nat.pow_le_pow_left (difference_bound u.1 v.1) 2
  have hys := Nat.pow_le_pow_left (difference_bound u.2 v.2) 2
  change x.natAbs^2 ≤ s^2 at hxs
  change y.natAbs^2 ≤ s^2 at hys
  refine ⟨x.natAbs,y.natAbs,?_,by omega,hd⟩
  by_contra! h
  have hx : x.natAbs = 0 := by nlinarith
  have hy : y.natAbs = 0 := by nlinarith
  have hx' := Int.natAbs_eq_zero.mp hx
  have hy' := Int.natAbs_eq_zero.mp hy
  dsimp [x] at hx'
  dsimp [y] at hy'
  exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

end BinaryQuadraticRepresentation

theorem OMA.solution : OMA.R_oeis_a347865_R1.H1 := by
  intro p hp hmod
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mpr hmod
  obtain ⟨a,b,hpos,hlt,k,hk⟩ :=
    BinaryQuadraticRepresentation.small_multiple p hp r hr.symm
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz,Nat.mul_zero] at hk
    omega
  have hklt : k < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases k
  · exact ⟨a,b,by omega⟩
  · have hdiv : 2 ∣ a^2 := by omega
    obtain ⟨z,hz⟩ := Nat.prime_two.dvd_of_dvd_pow hdiv
    exact ⟨b,z,by rw [hz] at hk; nlinarith⟩