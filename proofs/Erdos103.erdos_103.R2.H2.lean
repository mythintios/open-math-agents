import OMAReductions.R_Erdos103_erdos_103_R2
import Mathlib

/-! The squared-distance moment determines a circle about the centroid.
Each circle contains only O(sqrt n) separated points under the given diameter
bound. The coordinate estimates and circle bound are from chris01-dev's
merged circle-competitor proof for the two-minimizer variant of Erdos103. -/

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical ENNReal

namespace OMA.MomentLevels

lemma dist_sq_coord (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma abs_coord_le (p q : ℝ²) (i : Fin 2) : |p i - q i| ≤ dist p q := by
  have h := dist_sq_coord p q
  have hd : (0 : ℝ) ≤ dist p q := dist_nonneg
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1 - q 1)]) hd
  · exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 0 - q 0)]) hd

lemma sep_dist {n : ℕ} {B : Finset ℝ²} (hB : B ∈ separatedSets n) {x y : ℝ²}
    (hx : x ∈ B) (hy : y ∈ B) (hxy : x ≠ y) : 1 ≤ dist x y := by
  have hh := hB.2 (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
  change (1 : ℝ≥0∞) ≤ edist x y at hh
  rwa [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hh

lemma g_expand (B : Finset ℝ²) (p : ℝ²) :
    ∑ y ∈ B, dist p y ^ 2 = (B.card : ℝ) * (p 0 ^ 2 + p 1 ^ 2)
      - 2 * (p 0 * (∑ y ∈ B, y 0) + p 1 * (∑ y ∈ B, y 1))
      + ((∑ y ∈ B, y 0 ^ 2) + (∑ y ∈ B, y 1 ^ 2)) := by
  have h : ∀ y ∈ B, dist p y ^ 2
      = (p 0 ^ 2 + p 1 ^ 2) - (2 * (p 0 * y 0) + 2 * (p 1 * y 1)) + (y 0 ^ 2 + y 1 ^ 2) := by
    intro y _
    rw [dist_sq_coord]
    ring
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

lemma center_alg (N a b p0 p1 q0 q1 T : ℝ) (hN : 0 < N)
    (h : N * (p0 ^ 2 + p1 ^ 2) - 2 * (p0 * a + p1 * b) + T
      = N * (q0 ^ 2 + q1 ^ 2) - 2 * (q0 * a + q1 * b) + T) :
    (p0 - a / N) ^ 2 + (p1 - b / N) ^ 2 = (q0 - a / N) ^ 2 + (q1 - b / N) ^ 2 := by
  have hcx : N * (a / N) = a := by field_simp
  have hcy : N * (b / N) = b := by field_simp
  apply mul_left_cancel₀ hN.ne'
  linear_combination h - 2 * (p0 - q0) * hcx - 2 * (p1 - q1) * hcy

lemma centroid_coord (B : Finset ℝ²) (p : ℝ²) (hp : p ∈ B) (i : Fin 2) :
    |(B.card : ℝ) * p i - ∑ y ∈ B, y i| ≤ (B.card : ℝ) * Metric.diam (B : Set ℝ²) := by
  have h1 : (B.card : ℝ) * p i - ∑ y ∈ B, y i = ∑ y ∈ B, (p i - y i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [h1]
  calc |∑ y ∈ B, (p i - y i)| ≤ ∑ y ∈ B, |p i - y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _y ∈ B, Metric.diam (B : Set ℝ²) :=
        Finset.sum_le_sum (fun y hy => (abs_coord_le p y i).trans
          (Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
            (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hy)))
    _ = (B.card : ℝ) * Metric.diam (B : Set ℝ²) := by
        rw [Finset.sum_const, nsmul_eq_mul]

lemma centroid_sq (N s x d : ℝ) (hN : 0 < N) (h : |N * x - s| ≤ N * d) :
    (x - s / N) ^ 2 ≤ d ^ 2 := by
  have hcx : N * (s / N) = s := by field_simp
  have h' : N * |x - s / N| ≤ N * d := by
    have e : N * x - s = N * (x - s / N) := by rw [mul_sub, hcx]
    rw [e, abs_mul, abs_of_pos hN] at h
    exact h
  have h2 : |x - s / N| ≤ d := le_of_mul_le_mul_left h' hN
  have h3 := abs_le.mp h2
  exact sq_le_sq' h3.1 h3.2

lemma class_card {ι : Type*} (F : Finset ι) (u v : ι → ℝ) (ρ : ℝ)
    (h1 : ∀ i ∈ F, |u i| ≤ v i) (h2 : ∀ i ∈ F, u i ^ 2 + v i ^ 2 = ρ)
    (h3 : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → 1 ≤ (u i - u j) ^ 2 + (v i - v j) ^ 2) :
    (F.card : ℝ) ≤ 3 * Real.sqrt ρ + 3 := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = ⌈(10 / 7 : ℝ) * Real.sqrt ρ⌉ := ⟨_, rfl⟩
  have hinj : Set.InjOn (fun i => ⌊(10 / 7 : ℝ) * u i⌋) (F : Set ι) := by
    intro i hi j hj hij
    by_contra hne
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    have hij' : ⌊(10 / 7 : ℝ) * u i⌋ = ⌊(10 / 7 : ℝ) * u j⌋ := hij
    have hfl : |(10 / 7 : ℝ) * u i - (10 / 7 : ℝ) * u j| < 1 :=
      Int.abs_sub_lt_one_of_floor_eq_floor hij'
    have hsep := h3 i hi' j hj' hne
    have hi1 := abs_le.mp (h1 i hi')
    have hj1 := abs_le.mp (h1 j hj')
    have hi2 := h2 i hi'
    have hj2 := h2 j hj'
    have hfl' := abs_lt.mp hfl
    have hx : (u i - u j) ^ 2 < 49 / 100 := by nlinarith [hfl'.1, hfl'.2]
    have hs : 0 ≤ v i + v j := by linarith [hi1.1, hi1.2, hj1.1, hj1.2]
    rcases hs.eq_or_lt with hs0 | hspos
    · have hvi : v i = 0 := by linarith [hi1.1, hi1.2, hj1.1, hj1.2]
      have hvj : v j = 0 := by linarith [hi1.1, hi1.2, hj1.1, hj1.2]
      have hui : u i = 0 := by linarith [hi1.1, hi1.2]
      have huj : u j = 0 := by linarith [hj1.1, hj1.2]
      rw [hvi, hvj, hui, huj] at hsep
      norm_num at hsep
    · have h5 : -(v i + v j) ≤ u i + u j := by linarith [hi1.1, hj1.1]
      have h6 : u i + u j ≤ v i + v j := by linarith [hi1.2, hj1.2]
      have hsq : (u i + u j) ^ 2 ≤ (v i + v j) ^ 2 := sq_le_sq' h5 h6
      have e0 : (v i - v j) * (v i + v j) = -((u i - u j) * (u i + u j)) := by
        linear_combination hi2 - hj2
      have e : (v i - v j) ^ 2 * (v i + v j) ^ 2 = (u i - u j) ^ 2 * (u i + u j) ^ 2 := by
        calc (v i - v j) ^ 2 * (v i + v j) ^ 2 = ((v i - v j) * (v i + v j)) ^ 2 := by ring
          _ = (-((u i - u j) * (u i + u j))) ^ 2 := by rw [e0]
          _ = (u i - u j) ^ 2 * (u i + u j) ^ 2 := by ring
      have hmul : (v i - v j) ^ 2 * (v i + v j) ^ 2 ≤ (u i - u j) ^ 2 * (v i + v j) ^ 2 := by
        rw [e]
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have hle : (v i - v j) ^ 2 ≤ (u i - u j) ^ 2 :=
        le_of_mul_le_mul_right hmul (pow_pos hspos 2)
      linarith
  have hmaps : ∀ i ∈ F, ⌊(10 / 7 : ℝ) * u i⌋ ∈ Finset.Icc (-M) M := by
    intro i hi
    have hi2 := h2 i hi
    have hu : |u i| ≤ Real.sqrt ρ := Real.abs_le_sqrt (by nlinarith [sq_nonneg (v i)])
    have hu' := abs_le.mp hu
    have hM1 : (10 / 7 : ℝ) * Real.sqrt ρ ≤ (M : ℝ) := by
      rw [hM]
      exact Int.le_ceil _
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]
      push_cast
      linarith [hu'.1]
    · have hfl := Int.floor_le ((10 / 7 : ℝ) * u i)
      have h' : ((⌊(10 / 7 : ℝ) * u i⌋ : ℤ) : ℝ) ≤ (M : ℝ) := by linarith [hu'.2]
      exact_mod_cast h'
  have hcard : F.card ≤ (Finset.Icc (-M) M).card :=
    Finset.card_le_card_of_injOn _ (fun i hi => hmaps i hi) hinj
  rw [Int.card_Icc] at hcard
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Int.ceil_nonneg (by positivity)
  have hM2 : (M : ℝ) < (10 / 7 : ℝ) * Real.sqrt ρ + 1 := by
    rw [hM]
    exact Int.ceil_lt_add_one _
  have hcZ : (F.card : ℤ) ≤ 2 * M + 1 := by omega
  have hcR : (F.card : ℝ) ≤ 2 * (M : ℝ) + 1 := by exact_mod_cast hcZ
  nlinarith [Real.sqrt_nonneg ρ]

lemma circle_card (B : Finset ℝ²) (cx cy ρ : ℝ)
    (hρ : ∀ p ∈ B, (p 0 - cx) ^ 2 + (p 1 - cy) ^ 2 = ρ)
    (hsep : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) :
    (B.card : ℝ) ≤ 12 * Real.sqrt ρ + 12 := by
  have hsep' : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p hp q hq hpq
    have h := hsep p hp q hq hpq
    rw [← dist_sq_coord]
    nlinarith
  have ha := class_card (B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy))
    (fun p => p 0 - cx) (fun p => p 1 - cy) ρ
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hρ p (Finset.mem_filter.mp hp).1)
    (fun p hp q hq hpq => by
      have h := hsep' p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      nlinarith [h])
  have hb := class_card (B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy)))
    (fun p => p 0 - cx) (fun p => -(p 1 - cy)) ρ
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      have h := hρ p (Finset.mem_filter.mp hp).1
      nlinarith [h])
    (fun p hp q hq hpq => by
      have h := hsep' p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      nlinarith [h])
  have hc := class_card (B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx))
    (fun p => p 1 - cy) (fun p => p 0 - cx) ρ
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      have h := hρ p (Finset.mem_filter.mp hp).1
      nlinarith [h])
    (fun p hp q hq hpq => by
      have h := hsep' p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      nlinarith [h])
  have hd := class_card (B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx)))
    (fun p => p 1 - cy) (fun p => -(p 0 - cx)) ρ
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      have h := hρ p (Finset.mem_filter.mp hp).1
      nlinarith [h])
    (fun p hp q hq hpq => by
      have h := hsep' p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1 hpq
      nlinarith [h])
  have hcov : B ⊆ (B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy)
        ∪ B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy)))
      ∪ (B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx)
        ∪ B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx))) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases le_total |p 0 - cx| |p 1 - cy| with h | h
    · rcases abs_choice (p 1 - cy) with h' | h'
      · rw [h'] at h
        exact Or.inl (Or.inl ⟨hp, h⟩)
      · rw [h'] at h
        exact Or.inl (Or.inr ⟨hp, h⟩)
    · rcases abs_choice (p 0 - cx) with h' | h'
      · rw [h'] at h
        exact Or.inr (Or.inl ⟨hp, h⟩)
      · rw [h'] at h
        exact Or.inr (Or.inr ⟨hp, h⟩)
  have hle := Finset.card_le_card hcov
  have hu1 := Finset.card_union_le
    (B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy)
        ∪ B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy)))
    (B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx)
        ∪ B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx)))
  have hu2 := Finset.card_union_le
    (B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy))
    (B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy)))
  have hu3 := Finset.card_union_le
    (B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx))
    (B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx)))
  have hnat : B.card ≤ (B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy)).card
      + (B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy))).card
      + ((B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx)).card
      + (B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx))).card) := by
    omega
  have hreal : (B.card : ℝ) ≤ ((B.filter (fun p : ℝ² => |p 0 - cx| ≤ p 1 - cy)).card : ℝ)
      + ((B.filter (fun p : ℝ² => |p 0 - cx| ≤ -(p 1 - cy))).card : ℝ)
      + (((B.filter (fun p : ℝ² => |p 1 - cy| ≤ p 0 - cx)).card : ℝ)
      + ((B.filter (fun p : ℝ² => |p 1 - cy| ≤ -(p 0 - cx))).card : ℝ)) := by
    exact_mod_cast hnat
  linarith

lemma moment_fiber_card {n : ℕ} {B : Finset ℝ²} (hB : B ∈ separatedSets (n+1))
    (hd : Metric.diam (B : Set ℝ²) ≤ Real.sqrt (2*n)) (v : ℝ)
    (hv : v ∈ B.image (fun p => ∑ z ∈ B, dist p z ^ 2)) :
    ((B.filter (fun p => (∑ z ∈ B, dist p z ^ 2) = v)).card : ℝ) ≤
      24 * Real.sqrt n + 12 := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
  let cx := (∑ z ∈ B, z 0) / (B.card : ℝ)
  let cy := (∑ z ∈ B, z 1) / (B.card : ℝ)
  let ρ := (q 0-cx)^2 + (q 1-cy)^2
  have hN : 0 < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨q,hq⟩
  have hr : ρ ≤ 2 * Metric.diam (B : Set ℝ²)^2 := by
    have h₀ := centroid_sq _ _ _ _ hN (centroid_coord B q hq 0)
    have h₁ := centroid_sq _ _ _ _ hN (centroid_coord B q hq 1)
    dsimp [ρ,cx,cy]
    linarith
  have hs : Real.sqrt ρ ≤ 2*Real.sqrt n := by
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    have d2 := sq_le_sq' (show -(Real.sqrt (2*(n:ℝ))) ≤ Metric.diam (B : Set ℝ²) by
      linarith [Real.sqrt_nonneg (2*(n:ℝ)), Metric.diam_nonneg (s := (B:Set ℝ²))]) hd
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*(n:ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  apply le_trans (circle_card _ cx cy ρ ?_ ?_) (by linarith)
  · intro p hp
    have hj := (Finset.mem_filter.mp hp).2
    rw [g_expand,g_expand] at hj
    exact center_alg _ _ _ _ _ _ _ _ hN hj
  · intro p hp p' hp' hpp
    exact sep_dist hB (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp').1 hpp

end OMA.MomentLevels

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2.H2 := by
  classical
  intro m
  filter_upwards [eventually_ge_atTop ((36*(m+1))^2)] with n hn
  intro B hB hd
  let f := fun p : ℝ² => ∑ z ∈ B, dist p z ^ 2
  have hs : 36*((m:ℝ)+1) ≤ Real.sqrt n :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast hn)
  have hsum : (B.card : ℝ) = ∑ v ∈ B.image f, ((B.filter (fun p => f p = v)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image f B
  have bound : (B.card : ℝ) ≤ ((B.image f).card : ℝ)*(24*Real.sqrt n + 12) := by
    rw [hsum]
    calc
      _ ≤ ∑ _v ∈ B.image f, (24*Real.sqrt n + 12) :=
        Finset.sum_le_sum (fun v hv => OMA.MomentLevels.moment_fiber_card hB hd v hv)
      _ = _ := by simp [mul_add]
  have many : m ≤ (B.image f).card := by
    by_contra! hsmall
    have ht : ((B.image f).card : ℝ) ≤ m := by exact_mod_cast hsmall.le
    have hn' : 1 ≤ Real.sqrt n := by linarith [show 0 ≤ (m : ℝ) by positivity]
    have hcm : ((B.image f).card : ℝ)* (24*Real.sqrt n + 12) ≤
        (m:ℝ)*(36*Real.sqrt n) :=
      mul_le_mul ht (by linarith) (by positivity) (by positivity)
    have hms : (36*(m:ℝ))*Real.sqrt n ≤ Real.sqrt n * Real.sqrt n :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hcard : (B.card : ℝ) = n+1 := by exact_mod_cast hB.1
    nlinarith [Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  obtain ⟨S,hSB,hinj,himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (B : Set ℝ²) (B.image f) (by rw [Finset.coe_image]; exact Set.surjOn_image f _)
  exact ⟨S, hSB, many.trans (himg ▸ Finset.card_image_le), hinj⟩
