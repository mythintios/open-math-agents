import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

-- The compactness argument is from dk8827's merged minimizer proof.
-- The separated grid construction is adapted from chris01-dev's merged proof.
-- Its integer coordinates lie between zero and floor(sqrt n), inclusive.
open EuclideanGeometry Filter Finset
open Erdos103
open scoped Classical ENNReal

namespace OMA.DiameterMinimizers

set_option maxHeartbeats 1000000 in
theorem exists_minimizer (n : ℕ) : ∃ A : Finset ℝ², IsMinimiser n A := by
  cases n with
  | zero =>
    refine ⟨∅,⟨?_,?_⟩⟩
    · simp [separatedSets, Metric.IsSeparated']
    · intro B _
      simpa using (Metric.diam_nonneg (s := (B : Set ℝ²)))
  | succ n =>
    let radius : ℝ := n+1
    let S : Set (Fin (n+1) → ℝ²) :=
      {f | ∀ i j, i ≠ j → 1 ≤ dist (f i) (f j)}
    let T := S ∩ Metric.closedBall 0 radius
    have contCoord (i : Fin (n+1)) : Continuous (fun f : Fin (n+1) → ℝ² => f i) :=
      continuous_apply i
    have hRadius : 0 ≤ radius := by dsimp [radius]; positivity
    have hS : IsClosed S := by
      dsimp [S]
      simp_rw [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro j
      apply isClosed_iInter
      intro _
      exact isClosed_le continuous_const ((contCoord i).dist (contCoord j))
    have hT : IsCompact T := (isCompact_closedBall _ _).inter_left hS
    let pairs : Finset (Fin (n+1) × Fin (n+1)) := univ
    have hPairs : pairs.Nonempty := ⟨(0,0),mem_univ _⟩
    let cost (f : Fin (n+1) → ℝ²) : ℝ := pairs.sup' hPairs fun ij => dist (f ij.1) (f ij.2)
    have cost_pair (f : Fin (n+1) → ℝ²) (i j : Fin (n+1)) :
        dist (f i) (f j) ≤ cost f :=
      Finset.le_sup' (f := fun ij : Fin (n+1) × Fin (n+1) => dist (f ij.1) (f ij.2))
        (show (i,j) ∈ pairs from mem_univ _)
    have hCont : Continuous cost := by
      apply Continuous.finset_sup'_apply hPairs
      intro ij _
      exact (contCoord ij.1).dist (contCoord ij.2)
    have cost_diam (f : Fin (n+1) → ℝ²) : cost f = Metric.diam (Set.range f) := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro ij _
        exact Metric.dist_le_diam_of_mem (Set.finite_range f).isBounded ⟨_,rfl⟩ ⟨_,rfl⟩
      · apply Metric.diam_le_of_forall_dist_le ((dist_nonneg (x:=f 0) (y:=f 0)).trans (cost_pair f 0 0))
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact cost_pair f i j
    let f₀ (i : Fin (n+1)) : ℝ² := EuclideanSpace.single 0 (i.val : ℝ)
    have hFdist (i j : Fin (n+1)) : dist (f₀ i) (f₀ j) = |(i.val:ℝ)-(j.val:ℝ)| := by
      rw [show dist (f₀ i) (f₀ j) = dist (i.val:ℝ) (j.val:ℝ)
        from PiLp.dist_single_same 2 (fun _ : Fin 2 => ℝ) 0 _ _, Real.dist_eq]
    have hFi (i : Fin (n+1)) : (i.val:ℝ) ≤ radius := by
      dsimp [radius]
      exact_mod_cast (show i.val ≤ n+1 by omega)
    have hUpper (i j : Fin (n+1)) : dist (f₀ i) (f₀ j) ≤ radius := by
      rw [hFdist]
      exact abs_le.mpr ⟨by linarith [hFi j, show (0:ℝ) ≤ (i.val:ℝ) by positivity],
        by linarith [hFi i, show (0:ℝ) ≤ (j.val:ℝ) by positivity]⟩
    have hf₀ : f₀ ∈ T := by
      constructor
      · intro i j hij
        rw [hFdist]
        have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
        rcases lt_or_gt_of_ne hij' with hlt|hlt
        · have hh : (i.val:ℝ)+1 ≤ (j.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonpos (by linarith)]
          linarith
        · have hh : (j.val:ℝ)+1 ≤ (i.val:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
      · rw [Metric.mem_closedBall, dist_pi_le_iff hRadius]
        intro i
        have hZero : f₀ 0 = 0 := by simp [f₀]
        simpa only [hZero,Pi.zero_apply] using hUpper i 0
    obtain ⟨f,hf,hMin⟩ := hT.exists_isMinOn ⟨f₀,hf₀⟩ hCont.continuousOn
    have hcost₀ : cost f₀ ≤ radius := by
      apply Finset.sup'_le
      intro ij _
      exact hUpper ij.1 ij.2
    have hcost : cost f ≤ radius := (hMin hf₀).trans hcost₀
    have hInjective : Function.Injective f := by
      intro i j hEq
      by_contra h
      have hh := hf.1 i j h
      simp only [hEq,dist_self] at hh
      linarith
    let A : Finset ℝ² := univ.image f
    have hA : (A : Set ℝ²) = Set.range f := by
      ext x
      simp [A]
    refine ⟨A,⟨⟨?_,?_⟩,?_⟩⟩
    · simp [A,card_image_of_injective _ hInjective]
    · rw [hA]
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
      have hh := hf.1 i j (fun h => hij (congrArg f h))
      change (1:ℝ≥0∞) ≤ edist (f i) (f j)
      rw [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg]
      exact hh
    · intro B hB
      change Metric.diam (A:Set ℝ²) ≤ Metric.diam (B:Set ℝ²)
      rw [hA,←cost_diam]
      by_cases hLarge : radius ≤ Metric.diam (B:Set ℝ²)
      · exact hcost.trans hLarge
      have hCard : B.card = n+1 := hB.1
      let e : Fin (n+1) ≃ B := (equivFinOfCardEq hCard).symm
      let g (i : Fin (n+1)) : ℝ² := (e i : ℝ²) - (e 0 : ℝ²)
      have hDist (i j : Fin (n+1)) :
          dist (g i) (g j) = dist (e i : ℝ²) (e j : ℝ²) := dist_sub_right ..
      have hBound (i j : Fin (n+1)) : dist (g i) (g j) ≤ Metric.diam (B : Set ℝ²) := by
        rw [hDist]
        exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded (e i).property (e j).property
      have hg : g ∈ T := by
        constructor
        · intro i j hij
          rw [hDist]
          have hij' : (e i : ℝ²) ≠ (e j : ℝ²) := fun h => hij (e.injective (Subtype.ext h))
          have hh := hB.2 (e i).property (e j).property hij'
          change (1:ℝ≥0∞) ≤ edist (e i : ℝ²) (e j : ℝ²) at hh
          rwa [edist_dist,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hh
        · rw [Metric.mem_closedBall,dist_pi_le_iff hRadius]
          intro i
          have hZero : g 0 = 0 := sub_self _
          simpa only [hZero,Pi.zero_apply] using (hBound i 0).trans (le_of_not_ge hLarge)
      refine (hMin hg).trans ?_
      apply Finset.sup'_le
      intro ij _
      exact hBound ij.1 ij.2

end OMA.DiameterMinimizers

namespace OMA.E103

lemma dist_sq_coord (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma mem_separatedSets_of {n : ℕ} {B : Finset ℝ²} (hc : B.card = n)
    (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 1 ≤ dist x y) : B ∈ separatedSets n := by
  refine ⟨hc, ?_⟩
  intro x hx y hy hxy
  change (1 : ℝ≥0∞) ≤ edist x y
  rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  exact h x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hxy

lemma grid_coord (i j : ℕ) :
    (!₂[(i : ℝ), (j : ℝ)] : ℝ²) 0 = (i : ℝ) ∧ (!₂[(i : ℝ), (j : ℝ)] : ℝ²) 1 = (j : ℝ) := by
  constructor <;> simp

/-- Distinct naturals differ by at least one. -/
lemma nat_sq_sub (a b : ℕ) (h : a ≠ b) : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have h2 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h'
    nlinarith
  · have h2 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h'
    nlinarith

/-- Step 4: a separated n-set of small diameter (part of a square grid). -/

lemma exists_compact (n : ℕ) : ∃ C ∈ separatedSets n,
    Metric.diam (C : Set ℝ²) ≤ Real.sqrt (2*n) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.sqrt n + 1 := ⟨_, rfl⟩
  have hinj : Function.Injective
      (fun ij : ℕ × ℕ => (!₂[(ij.1 : ℝ), (ij.2 : ℝ)] : ℝ²)) := by
    intro a b hab
    have h0 : (!₂[(a.1 : ℝ), (a.2 : ℝ)] : ℝ²) 0 = (!₂[(b.1 : ℝ), (b.2 : ℝ)] : ℝ²) 0 :=
      congrArg (fun v : ℝ² => v 0) hab
    have h1 : (!₂[(a.1 : ℝ), (a.2 : ℝ)] : ℝ²) 1 = (!₂[(b.1 : ℝ), (b.2 : ℝ)] : ℝ²) 1 :=
      congrArg (fun v : ℝ² => v 1) hab
    rw [(grid_coord _ _).1, (grid_coord _ _).1] at h0
    rw [(grid_coord _ _).2, (grid_coord _ _).2] at h1
    have h0' : (a.1 : ℝ) = (b.1 : ℝ) := h0
    have h1' : (a.2 : ℝ) = (b.2 : ℝ) := h1
    exact Prod.ext (Nat.cast_injective h0') (Nat.cast_injective h1')
  have hcard : n ≤ (((Finset.range m) ×ˢ (Finset.range m)).image
      (fun ij : ℕ × ℕ => (!₂[(ij.1 : ℝ), (ij.2 : ℝ)] : ℝ²))).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range, hm]
    exact (Nat.lt_succ_sqrt n).le
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcard
  have hC : ∀ p ∈ C, ∃ i j : ℕ, i < m ∧ j < m ∧ p 0 = (i : ℝ) ∧ p 1 = (j : ℝ) := by
    intro p hp
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp (hCsub hp)
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    exact ⟨ij.1, ij.2, hij.1, hij.2, (grid_coord _ _).1, (grid_coord _ _).2⟩
  refine ⟨C, mem_separatedSets_of hCcard ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨i, j, hi, hj, hp0, hp1⟩ := hC p hp
    obtain ⟨i', j', hi', hj', hq0, hq1⟩ := hC q hq
    have hd : 1 ≤ dist p q ^ 2 := by
      rw [dist_sq_coord, hp0, hp1, hq0, hq1]
      by_cases hii : i = i'
      · by_cases hjj : j = j'
        · exfalso
          apply hpq
          have hz : dist p q ^ 2 = 0 := by
            rw [dist_sq_coord, hp0, hp1, hq0, hq1, hii, hjj]
            ring
          exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hz)
        · nlinarith [nat_sq_sub j j' hjj, sq_nonneg ((i : ℝ) - (i' : ℝ))]
      · nlinarith [nat_sq_sub i i' hii, sq_nonneg ((j : ℝ) - (j' : ℝ))]
    nlinarith [dist_nonneg (x := p) (y := q)]
  · apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro p hp q hq
    obtain ⟨i,j,hi,hj,hp0,hp1⟩ := hC p (Finset.mem_coe.mp hp)
    obtain ⟨i',j',hi',hj',hq0,hq1⟩ := hC q (Finset.mem_coe.mp hq)
    have bound (u v : ℕ) (hu : u < m) (hv : v < m) :
        ((u : ℝ)-(v : ℝ))^2 ≤ (Nat.sqrt n : ℝ)^2 := by
      have hu' : (u : ℝ) ≤ Nat.sqrt n := by exact_mod_cast (show u ≤ Nat.sqrt n by omega)
      have hv' : (v : ℝ) ≤ Nat.sqrt n := by exact_mod_cast (show v ≤ Nat.sqrt n by omega)
      apply sq_le_sq' <;> linarith [Nat.cast_nonneg (α := ℝ) u, Nat.cast_nonneg (α := ℝ) v]
    have hn : (Nat.sqrt n : ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
    apply (Real.le_sqrt (by positivity) (by positivity)).2
    rw [dist_sq_coord, hp0, hp1, hq0, hq1]
    linarith [bound i i' hi hi', bound j j' hj hj']

end OMA.E103

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H1 := by
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨A,hA⟩ := OMA.DiameterMinimizers.exists_minimizer n
  obtain ⟨C,hC,hdiam⟩ := OMA.E103.exists_compact n
  exact ⟨A,hA,(hA.2 hC).trans hdiam⟩
