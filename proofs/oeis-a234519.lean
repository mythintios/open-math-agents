import OMAStatements.S_oeis_a234519

/-!
OEIS A234519. The argument reduces a collision to two powers of a common base,
then bounds the abundancy of the reduced larger index using the prime support
of that base. A finite certificate covers the smaller bases.

Credit: @mythintios
-/

open scoped BigOperators ArithmeticFunction
namespace A234519

private theorem eq_pow_of_coprime (a b x y : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) (hab : a.Coprime b) (h : x ^ b = y ^ a) :
    ∃ c : ℕ, 0 < c ∧ x = c ^ a ∧ y = c ^ b := by
  have hf (p : ℕ) : b * x.factorization p = a * y.factorization p := by
    simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using
      congrArg (fun n : ℕ => n.factorization p) h
  have hdiv (p : ℕ) : a ∣ x.factorization p :=
    hab.dvd_of_dvd_mul_left (by rw [hf p]; exact dvd_mul_right _ _)
  let f : ℕ →₀ ℕ := x.factorization.mapRange (fun e => e / a) (Nat.zero_div _)
  have f_apply (p : ℕ) : f p = x.factorization p / a := Finsupp.mapRange_apply
  have fprime : ∀ p ∈ f.support, Nat.Prime p := by
    intro p hp
    apply Nat.prime_of_mem_primeFactors (n := x)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    intro hz
    exact (Finsupp.mem_support_iff.mp hp) (by rw [f_apply, hz, Nat.zero_div])
  let c := f.prod (fun p e => p ^ e)
  have hcf : c.factorization = f := Nat.prod_pow_factorization_eq_self fprime
  have hc : 0 < c := by
    unfold c Finsupp.prod
    exact Finset.prod_pos fun p hp => pow_pos (fprime p hp).pos _
  refine ⟨c, hc, ?_, ?_⟩
  · apply Nat.factorization_inj hx.ne' (pow_ne_zero _ hc.ne')
    ext p
    rw [Nat.factorization_pow, hcf, Finsupp.smul_apply, nsmul_eq_mul, f_apply]
    change x.factorization p = a * (x.factorization p / a)
    rw [Nat.mul_comm a, Nat.div_mul_cancel (hdiv p)]
  · apply Nat.factorization_inj hy.ne' (pow_ne_zero _ hc.ne')
    ext p
    rw [Nat.factorization_pow, hcf, Finsupp.smul_apply, nsmul_eq_mul, f_apply]
    change y.factorization p = b * (x.factorization p / a)
    apply Nat.eq_of_mul_eq_mul_left ha
    calc
      a * y.factorization p = b * x.factorization p := (hf p).symm
      _ = b * ((x.factorization p / a) * a) := by rw [Nat.div_mul_cancel (hdiv p)]
      _ = a * (b * (x.factorization p / a)) := by ac_rfl

def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private theorem sigma_pos {n : ℕ} (hn : 0 < n) : 0 < sigma n := by
  have hmem : n ∈ n.divisors := Nat.mem_divisors_self _ hn.ne'
  exact hn.trans_le (Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem)

noncomputable def k (n : ℕ) : ℝ := (sigma n : ℝ) ^ ((1 : ℝ) / n)

theorem collision_powers {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : k m = k n) :
    ∃ c : ℕ, 0 < c ∧ sigma m = c ^ (m / m.gcd n) ∧ sigma n = c ^ (n / m.gcd n) := by
  let d := m.gcd n
  let a := m / d
  let b := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hm
  have hb : 0 < b := Nat.div_gcd_pos_of_pos_right _ hn
  have hma : a * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_left m n)
  have hnb : b * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_right m n)
  have hk (j : ℕ) (hj : 0 < j) : k j ^ j = (sigma j : ℝ) := by
    rw [k, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [div_mul_cancel₀ _ (by exact_mod_cast hj.ne'), Real.rpow_one]
  have hp : (sigma m : ℝ) ^ b = (sigma n : ℝ) ^ a := by
    rw [← hk m hm, ← hk n hn, ← pow_mul, ← pow_mul, h]
    congr 1
    calc
      m * b = (a * d) * b := by rw [hma]
      _ = (b * d) * a := by ac_rfl
      _ = n * a := by rw [hnb]
  exact eq_pow_of_coprime a b (sigma m) (sigma n) ha hb
    (sigma_pos hm) (sigma_pos hn) (Nat.coprime_div_gcd_div_gcd hd) (by exact_mod_cast hp)

theorem sigma_mul_lower {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    r * sigma d ≤ sigma (d * r) := by
  let f (t : ℕ) := r * t
  have hf : Set.InjOn f (↑d.divisors : Set ℕ) := by
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hr h
  have hsub : d.divisors.image f ⊆ (d * r).divisors := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
    refine Nat.mem_divisors.mpr ⟨?_, (Nat.mul_pos hd hr).ne'⟩
    rw [mul_comm d r]
    exact Nat.mul_dvd_mul_left r (Nat.mem_divisors.mp hu).1
  calc
    r * sigma d = ∑ t ∈ d.divisors.image f, t := by
      rw [Finset.sum_image hf, sigma, Finset.mul_sum]
    _ ≤ sigma (d * r) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _

theorem sigma_mul_upper {d r : ℕ} (hd : 0 < d) (hr : 0 < r) :
    sigma (d * r) ≤ sigma d * sigma r := by
  classical
  have hs (t) (ht : t ∈ (d * r).divisors) :
      ∃ z ∈ d.divisors ×ˢ r.divisors, z.1 * z.2 = t := by
    obtain ⟨u, v, hu, hv, heq⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp ht).1
    exact ⟨(u, v), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu, hd.ne'⟩,
      Nat.mem_divisors.mpr ⟨hv, hr.ne'⟩⟩, heq⟩
  let f (t : ℕ) : ℕ × ℕ := if ht : t ∈ (d * r).divisors then (hs t ht).choose else (0, 0)
  have he (t) (ht : t ∈ (d * r).divisors) : (f t).1 * (f t).2 = t := by
    dsimp only [f]
    rw [dif_pos ht]
    exact (hs t ht).choose_spec.2
  have hf : Set.InjOn f (↑(d * r).divisors : Set ℕ) := by
    intro x hx y hy h
    rw [← he x hx, ← he y hy, h]
  have hsub : (d * r).divisors.image f ⊆ d.divisors ×ˢ r.divisors := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    dsimp only [f]
    rw [dif_pos ht]
    exact (hs t ht).choose_spec.1
  calc
    sigma (d * r) = ∑ z ∈ (d * r).divisors.image f, z.1 * z.2 := by
      rw [sigma, Finset.sum_image hf]
      exact Finset.sum_congr rfl fun t ht => (he t ht).symm
    _ ≤ ∑ z ∈ d.divisors ×ˢ r.divisors, z.1 * z.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    _ = sigma d * sigma r := by
      rw [Finset.sum_product, sigma, sigma, Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem sigma_gt_self {n : ℕ} (hn : 1 < n) : n < sigma n := by
  have hn0 : n ≠ 0 := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩
  have hle : (∑ t ∈ ({1, n} : Finset ℕ), t) ≤ sigma n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
  rw [Finset.sum_insert (by simpa using hn.ne), Finset.sum_singleton] at hle
  omega

theorem reduced_gap_bound {d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hab : a ≤ b)
    (hma : sigma (d * a) = c ^ a) (hnb : sigma (d * b) = c ^ b) :
    a * c ^ (b - a) ≤ sigma b := by
  have hb : 0 < b := ha.trans_le hab
  have hlow : a * sigma d ≤ c ^ a := hma ▸ sigma_mul_lower hd ha
  have hupp : c ^ b ≤ sigma d * sigma b := hnb ▸ sigma_mul_upper hd hb
  have hpower : c ^ b = c ^ a * c ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_of_le hab]
  have hmul := Nat.mul_le_mul_right (c ^ (b - a)) hlow
  rw [← hpower, mul_assoc] at hmul
  have hlast := hmul.trans hupp
  apply Nat.le_of_mul_le_mul_left _ (sigma_pos hd)
  simpa [mul_assoc, mul_comm, mul_left_comm] using hlast
/-- Once a common base is known, a small enough abundancy bound excludes a gap. -/
theorem incompatible_abundancy {a b c : ℕ} (ha : 2 ≤ a) (hab : a < b) (hc : 2 ≤ c)
    (hgap : a * c ^ (b - a) ≤ sigma b) (hbound : 3 * sigma b < 2 * c * b) : False := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b = a + j + 1 := ⟨b - a - 1, by omega⟩
  have hpow (i : ℕ) : i + 3 ≤ 3 * c ^ i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      have h := Nat.mul_le_mul_right 2 ih
      have h' := Nat.mul_le_mul_left (3 * c ^ i) hc
      omega
  have hx : 3 * (a * c ^ (b - a)) ≤ 3 * sigma b := Nat.mul_le_mul_left _ hgap
  have hy : 2 * c * b ≤ 3 * (a * c ^ (b - a)) := by
    have hdiff : b - a = j + 1 := by omega
    rw [hdiff, pow_succ]
    have h₁ : 2 * b ≤ a * (j + 3) := by
      have := Nat.mul_le_mul_right (j + 1) ha
      nlinarith
    have h₂ := Nat.mul_le_mul_left a (hpow j)
    calc
      2 * c * b = (2 * b) * c := by ring
      _ ≤ (a * (j + 3)) * c := Nat.mul_le_mul_right _ h₁
      _ ≤ (a * (3 * c ^ j)) * c := Nat.mul_le_mul_right _ h₂
      _ = 3 * (a * (c ^ j * c)) := by ring
  omega

theorem dyadic_tail_constants {k : ℕ} (hk : 10 ≤ k) :
    40 * (8 + 6 * (k + 1)) < 3 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem dyadic_head_constants {k : ℕ} (hk : 10 ≤ k) :
    60 * (3 + 48 * (k + 1)) < 38 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    omega
end A234519

open scoped BigOperators
namespace A234519

private theorem sigma_le_sq (n : ℕ) : sigma n ≤ n ^ 2 := by
  have hsub : n.divisors ⊆ Finset.Icc 1 n := by
    intro x hx
    obtain ⟨hdiv, hn⟩ := Nat.mem_divisors.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun h => hn (by simpa [h] using hdiv)),
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdiv⟩
  calc
    sigma n ≤ ∑ _ ∈ n.divisors, n := by
      apply Finset.sum_le_sum
      intro x hx
      exact (Finset.mem_Icc.mp (hsub hx)).2
    _ = n.divisors.card * n := by simp
    _ ≤ n ^ 2 := by
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      have hcard' : n.divisors.card ≤ n := by omega
      simpa [pow_two] using Nat.mul_le_mul_right n hcard'

private theorem sq_lt_three_pow (j : ℕ) : (j + 4) ^ 2 < 3 ^ (j + 3) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h : (j + 1 + 4) ^ 2 < (j + 4) ^ 2 * 3 := by
      have he : (j + 4) ^ 2 * 3 = (j + 1 + 4) ^ 2 + (2 * j ^ 2 + 14 * j + 23) := by ring
      rw [he]
      omega
    change (j + 1 + 4) ^ 2 < 3 ^ (j + 1 + 3)
    have hpow : j + 1 + 3 = (j + 3) + 1 := by omega
    rw [hpow, pow_succ]
    exact h.trans (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 3))

private theorem sigma_lt_three_pow {b : ℕ} (hb : 3 ≤ b) : sigma b < 3 ^ (b - 1) := by
  rcases Nat.eq_or_lt_of_le hb with rfl | hb'
  · decide
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 4 ≤ b by omega)
    have h : b = j + 4 := by omega
    have hpow : b - 1 = j + 3 := by omega
    rw [hpow]
    exact (sigma_le_sq b).trans_lt (by simpa [h] using sq_lt_three_pow j)

theorem no_multiple_collision {d b : ℕ} (hd : 1 < d) (hb : 1 < b) :
    sigma (d * b) < sigma d ^ b := by
  have hsd := sigma_gt_self hd
  have hdpos : 0 < d := by omega
  have hbpos : 0 < b := by omega
  have hsd3 : 3 ≤ sigma d := by omega
  by_cases hb2 : b = 2
  · subst b
    by_cases hd2 : d = 2
    · subst d
      decide
    · have hsmall : sigma 2 < sigma d := by
        have h2 : sigma 2 = 3 := by decide
        omega
      have h := Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0 < sigma d)
      simpa [pow_two] using (sigma_mul_upper hdpos hbpos).trans_lt h
  · have hsmall : sigma b < sigma d ^ (b - 1) :=
      (sigma_lt_three_pow (by omega : 3 ≤ b)).trans_le (Nat.pow_le_pow_left hsd3 _)
    have h := Nat.mul_lt_mul_of_pos_left hsmall (by omega : 0 < sigma d)
    have he : b = (b - 1) + 1 := by omega
    calc
      sigma (d * b) ≤ sigma d * sigma b := sigma_mul_upper hdpos hbpos
      _ < sigma d * sigma d ^ (b - 1) := h
      _ = sigma d ^ ((b - 1) + 1) := by rw [pow_succ, mul_comm]
      _ = sigma d ^ b := congrArg (sigma d ^ ·) he.symm

theorem incompatible_abundancy_gap_ge_two {a b c : ℕ} (ha : 2 ≤ a) (hab : a + 2 ≤ b)
    (hc : 2 ≤ c) (hgap : a * c ^ (b - a) ≤ sigma b) (hbound : sigma b < 2 * b) : False := by
  have hpow (j : ℕ) (hj : 2 ≤ j) : j + 2 ≤ c ^ j := by
    induction j, hj using Nat.le_induction with
    | base => exact Nat.pow_le_pow_left hc 2
    | succ j hj ih =>
      rw [pow_succ]
      have h := Nat.mul_le_mul_right 2 ih
      have h' := Nat.mul_le_mul_left (c ^ j) hc
      omega
  have hj : 2 ≤ b - a := by omega
  have hlow : 2 * b ≤ a * ((b - a) + 2) := by
    have h := Nat.mul_le_mul_right (b - a) ha
    calc
      2 * b = 2 * (b - a) + 2 * a := by omega
      _ ≤ a * (b - a) + 2 * a := Nat.add_le_add_right h _
      _ = a * ((b - a) + 2) := by ring
  exact (not_lt_of_ge ((hlow.trans (Nat.mul_le_mul_left a (hpow _ hj))).trans hgap)) hbound

theorem incompatible_abundancy_six {a b : ℕ} (ha : 2 ≤ a) (hab : a < b)
    (hgap : a * 6 ^ (b - a) ≤ sigma b) (hbound : sigma b < 5 * b) : False := by
  by_cases hk : b = a + 1
  · subst b
    have hdiff : a + 1 - a = 1 := by omega
    rw [hdiff, pow_one] at hgap
    by_cases ha' : 5 ≤ a
    · omega
    · interval_cases a
      · exact (by decide : ¬ (2 * 6 ≤ sigma 3)) hgap
      · exact (by decide : ¬ (3 * 6 ≤ sigma 4)) hgap
      · exact (by decide : ¬ (4 * 6 ≤ sigma 5)) hgap
  · have hj : 2 ≤ b - a := by omega
    have hpow (j : ℕ) (hj : 2 ≤ j) : 5 * (j + 2) ≤ 2 * 6 ^ j := by
      induction j, hj using Nat.le_induction with
      | base => decide
      | succ j hj ih =>
        rw [pow_succ]
        omega
    have h₁ : 2 * b ≤ a * ((b - a) + 2) := by
      have h := Nat.mul_le_mul_right (b - a) ha
      calc
        2 * b = 2 * (b - a) + 2 * a := by omega
        _ ≤ a * (b - a) + 2 * a := Nat.add_le_add_right h _
        _ = a * ((b - a) + 2) := by ring
    have h₂ : 2 * (5 * b) ≤ 2 * (a * 6 ^ (b - a)) := by
      calc
        2 * (5 * b) = 5 * (2 * b) := by ring
        _ ≤ 5 * (a * ((b - a) + 2)) := Nat.mul_le_mul_left 5 h₁
        _ = a * (5 * ((b - a) + 2)) := by ring
        _ ≤ a * (2 * 6 ^ (b - a)) := Nat.mul_le_mul_left a (hpow _ hj)
        _ = 2 * (a * 6 ^ (b - a)) := by ring
    omega

end A234519

open scoped BigOperators ArithmeticFunction
open Finset
namespace A234519

def geom (p n : ℕ) : ℕ := ∑ i ∈ range n, p ^ i

theorem geom_dvd_of_dvd {a b p : ℕ} (h : a ∣ b) : geom p a ∣ geom p b := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [Nat.mul_succ]
    change geom p a ∣ (∑ i ∈ range (a * k + a), p ^ i)
    rw [sum_range_add]
    simp_rw [pow_add, ← mul_sum]
    exact dvd_add ih (dvd_mul_left _ _)

private theorem geom_gt {p r : ℕ} (hp : 1 < p) (hr : 1 < r) : r < geom p r := by
  unfold geom
  have h := Finset.sum_lt_sum (s := range r) (f := fun _ => (1 : ℕ)) (g := fun j => p ^ j)
    (fun j _ => Nat.one_le_pow j p (by omega))
    ⟨1, mem_range.mpr hr, by simpa using hp⟩
  simpa using h

private theorem cast_pow_eq_one {p r q : ℕ} (hq : q.Prime) (hd : q ∣ geom p r) :
    (p : ZMod q) ^ r = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hsum : (∑ i ∈ range r, (p : ZMod q) ^ i) = 0 := by
    simpa [geom] using (CharP.cast_eq_zero_iff (ZMod q) q (geom p r)).2 hd
  have hh := geom_sum_mul (p : ZMod q) r
  rw [hsum, zero_mul] at hh
  exact sub_eq_zero.mp hh.symm

theorem geom_prime_dvd_sub_one {p r q : ℕ} (hr : r.Prime) (hq : q.Prime) (hne : q ≠ r)
    (hd : q ∣ geom p r) : r ∣ q - 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hsum : (∑ i ∈ range r, (p : ZMod q) ^ i) = 0 := by
    simpa [geom] using (CharP.cast_eq_zero_iff (ZMod q) q (geom p r)).2 hd
  have hpow := cast_pow_eq_one hq hd
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hr.ne_zero] at hpow
    exact zero_ne_one hpow
  have hp1 : (p : ZMod q) ≠ 1 := by
    intro ho
    rw [ho] at hsum
    have hc : (r : ZMod q) = 0 := by simpa using hsum
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((CharP.cast_eq_zero_iff (ZMod q) q r).mp hc))
  have hord : orderOf (p : ZMod q) = r :=
    (Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow) |>.resolve_left
      (mt orderOf_eq_one_iff.mp hp1)
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hp0

theorem geom_prime_sq_not_dvd {p r : ℕ} (hr : r.Prime) (hodd : Odd r)
    (hd : r ∣ geom p r) : ¬ r ^ 2 ∣ geom p r := by
  let : Fact r.Prime := ⟨hr⟩
  have hz : (p : ZMod r) ^ r = 1 := cast_pow_eq_one hr hd
  have hp1 : (p : ZMod r) = 1 := by simpa [ZMod.pow_card] using hz
  have hxy : (r : ℤ) ∣ (p : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [hp1, sub_self]
  have hnp : ¬ (r : ℤ) ∣ (p : ℤ) := by
    intro h
    have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
    push_cast at hz'
    exact zero_ne_one (hz'.symm.trans hp1)
  have he := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hr)
    hodd hxy hnp
  have he' : emultiplicity (r : ℤ) (geom p r : ℤ) = 1 := by simpa [geom] using he
  intro hd2
  have hh := (emultiplicity_eq_coe (a := (r : ℤ)) (b := (geom p r : ℤ)) (n := 1)).mp
    (by simpa using he')
  exact hh.2 (by exact_mod_cast hd2)

private theorem exists_other_prime_dvd_geom {p r : ℕ} (hp : 1 < p) (hr : r.Prime)
    (hne : r ≠ 2) : ∃ q, q.Prime ∧ q ∣ geom p r ∧ q ≠ r := by
  have hgt := geom_gt hp hr.one_lt
  by_cases hd : r ∣ geom p r
  · obtain ⟨k, hk⟩ := hd
    have hk1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at hk
      omega
    obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    refine ⟨q, hq, hk ▸ dvd_mul_of_dvd_right hqk r, ?_⟩
    rintro rfl
    apply geom_prime_sq_not_dvd hr (hr.odd_of_ne_two hne) ⟨k, hk⟩
    rw [hk, pow_two]
    exact mul_dvd_mul_left _ hqk
  · obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (ne_of_gt (hr.one_lt.trans hgt))
    exact ⟨q, hq, hqg, fun h => hd (h ▸ hqg)⟩

theorem smooth_geom_support {p e c : ℕ} (hp : 1 < p) (he : 0 < e)
    (hs : ∀ q : ℕ, q.Prime → q ∣ geom p (e + 1) → q ∣ c) :
    ∃ r : ℕ, r.Prime ∧ r ∣ e + 1 ∧ geom p r ∣ geom p (e + 1) ∧
      (r = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ r ∣ q - 1) := by
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show e + 1 ≠ 1 by omega)
  have hg := geom_dvd_of_dvd (p := p) hd
  refine ⟨r, hr, hd, hg, ?_⟩
  by_cases h : r = 2
  · exact Or.inl h
  · obtain ⟨q, hq, hqg, hqr⟩ := exists_other_prime_dvd_geom hp hr h
    exact Or.inr ⟨q, hq, hs q hq (hqg.trans hg), geom_prime_dvd_sub_one hr hq hqr hqg⟩

/-- The factor indexed by p in the Euler product for the divisor sum. -/
theorem geom_factorization_dvd_sigma {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    geom p (n.factorization p + 1) ∣ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
  simp only [mul_one]
  exact Finset.dvd_prod_of_mem (fun t => geom t (n.factorization t + 1))
    (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)

/-- A prime dividing n is witnessed by a short geometric sum supported on the prime factors of c. -/
theorem smooth_sigma_prime {n p c b : ℕ} (hn : 0 < n) (hc : 2 ≤ c) (hp : p.Prime)
    (hpn : p ∣ n) (hpow : ArithmeticFunction.sigma 1 n = c ^ b) :
    ∃ r : ℕ, r.Prime ∧ r ≤ c ∧
      (∀ q : ℕ, q.Prime → q ∣ geom p r → q ∣ c) ∧
      (r = 2 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ r ∣ q - 1) := by
  let e := n.factorization p
  have he : 0 < e := hp.factorization_pos_of_dvd hn.ne' hpn
  have hdiv : geom p (e + 1) ∣ ArithmeticFunction.sigma 1 n :=
    geom_factorization_dvd_sigma hn hp hpn
  have hs (q : ℕ) (hq : q.Prime) (hd : q ∣ geom p (e + 1)) : q ∣ c := by
    exact hq.dvd_of_dvd_pow (hd.trans (hpow ▸ hdiv))
  obtain ⟨r, hr, _, hgeom, hcase⟩ := smooth_geom_support hp.one_lt he hs
  refine ⟨r, hr, ?_, fun q hq hd => hs q hq (hd.trans hgeom), hcase⟩
  rcases hcase with rfl | ⟨q, hq, hqc, hrq⟩
  · exact hc
  · exact (Nat.le_of_dvd (by have := hq.two_le; omega) hrq).trans
      ((Nat.sub_le _ _).trans (Nat.le_of_dvd (by omega) hqc))


theorem geom_pos (p : ℕ) {r : ℕ} (hr : 0 < r) : 0 < geom p r := by
  unfold geom
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hr)
  exact lt_of_lt_of_le Nat.zero_lt_one (by simpa using h)

theorem geom_eq_div_pow_sub {p : ℕ} (hp : 1 < p) (r : ℕ) :
    geom p r = (p ^ r - 1) / (p - 1) := by
  have h : geom p r * (p - 1) = p ^ r - 1 := geom_sum_mul_of_one_le hp.le r
  rw [← h, Nat.mul_div_cancel _ (by omega : 0 < p - 1)]

/-- For at least two terms, the geometric sum is strictly increasing in its base. -/
theorem geom_strictMono {n : ℕ} (hn : 1 < n) : StrictMono (fun p => geom p n) := by
  intro a b hab
  unfold geom
  apply Finset.sum_lt_sum
  · intro j _
    exact Nat.pow_le_pow_left hab.le j
  · exact ⟨1, mem_range.mpr hn, by simpa using hab⟩

theorem geom_succ_le_add_one_pow (p n : ℕ) : geom p (n + 1) ≤ (p + 1) ^ n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Finset.sum_range_succ]
    change geom p (n + 1) + p ^ (n + 1) ≤ (p + 1) ^ (n + 1)
    rw [pow_succ p, pow_succ (p + 1), mul_add, mul_one, add_comm ((p + 1) ^ n * p)]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))

theorem geom_succ_lt_two_mul_pow {p : ℕ} (hp : 1 < p) (e : ℕ) :
    geom p (e + 1) < 2 * p ^ e := by
  have heq : geom p (e + 1) * (p - 1) = p ^ (e + 1) - 1 :=
    geom_sum_mul_of_one_le (by omega : 1 ≤ p) _
  have hx : p ≤ 2 * (p - 1) := by omega
  have hpos : 0 < p ^ (e + 1) := pow_pos (by omega) _
  apply (Nat.mul_lt_mul_right (show 0 < p - 1 by omega)).mp
  calc
    geom p (e + 1) * (p - 1) = p ^ (e + 1) - 1 := heq
    _ < p ^ (e + 1) := by omega
    _ ≤ 2 * p ^ e * (p - 1) := by
      rw [pow_succ]
      calc
        p ^ e * p ≤ p ^ e * (2 * (p - 1)) := Nat.mul_le_mul_left _ hx
        _ = 2 * p ^ e * (p - 1) := by ac_rfl

private theorem not_three_dvd_sq_add_one (p : ℕ) : ¬ 3 ∣ p ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have hp := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases h : p % 3 <;> norm_num

private theorem not_four_dvd_sq_add_one (p : ℕ) : ¬ 4 ∣ p ^ 2 + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
  have hp := Nat.mod_lt p (by decide : 0 < 4)
  interval_cases h : p % 4 <;> norm_num

/-- If all prime factors of a geometric sum are 2 or 3, it has at most two terms. -/
theorem eq_two_of_geom_two_three_smooth {p n : ℕ} (hp : 1 < p) (hn : 1 < n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ geom p n → q = 2 ∨ q = 3) : n = 2 := by
  have only_two (r : ℕ) (hr : r.Prime) (hd : r ∣ n) : r = 2 := by
    by_contra hne
    obtain ⟨q, hq, hqg, hqr⟩ := exists_other_prime_dvd_geom hp hr hne
    have hrq := geom_prime_dvd_sub_one hr hq hqr hqg
    rcases hs q hq (hqg.trans (geom_dvd_of_dvd hd)) with rfl | rfl
    · have h := Nat.le_of_dvd (by decide : 0 < 2 - 1) hrq
      have := hr.two_le
      omega
    · have h := Nat.le_of_dvd (by decide : 0 < 3 - 1) hrq
      have := hr.two_le
      omega
  obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hn)
  rw [only_two r hr hrd] at hrd
  obtain ⟨t, ht⟩ := hrd
  by_contra hne
  have ht1 : t ≠ 1 := by
    intro ht1
    rw [ht1, mul_one] at ht
    exact hne ht
  obtain ⟨s, hs', hsd⟩ := Nat.exists_prime_and_dvd ht1
  rw [only_two s hs' (ht ▸ dvd_mul_of_dvd_right hsd 2)] at hsd
  have h4 : 4 ∣ n := by
    rw [ht]
    exact mul_dvd_mul_left 2 hsd
  have hfac : geom p 4 = (p + 1) * (p ^ 2 + 1) := by
    simp [geom, Finset.sum_range_succ]
    ring
  have hsquare (q : ℕ) (hq : q.Prime) (hqd : q ∣ p ^ 2 + 1) : q = 2 := by
    rcases hs q hq ((hfac ▸ dvd_mul_of_dvd_right hqd (p + 1)).trans
      (geom_dvd_of_dvd h4)) with h | rfl
    · exact h
    · exact (not_three_dvd_sq_add_one p hqd).elim
  have hgt : 2 < p ^ 2 + 1 := by nlinarith
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : p ^ 2 + 1 ≠ 1)
  rw [hsquare q hq hqd] at hqd
  obtain ⟨v, hv⟩ := hqd
  obtain ⟨u, hu, hud⟩ := Nat.exists_prime_and_dvd (by omega : v ≠ 1)
  have hueq : u = 2 := hsquare u hu (hv ▸ dvd_mul_of_dvd_right hud 2)
  rw [hueq] at hud
  exact not_four_dvd_sq_add_one p (hv ▸ mul_dvd_mul_left 2 hud)

theorem geom_two (p : ℕ) : geom p 2 = p + 1 := by
  simp [geom, Finset.sum_range_succ, Nat.add_comm]

/-- Every divisor-sum value supported on 2 and 3 comes from a squarefree integer. -/
theorem factorization_eq_one_of_sigma_two_three_smooth {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hd : p ∣ n)
    (hs : ∀ q : ℕ, q.Prime → q ∣ ArithmeticFunction.sigma 1 n → q = 2 ∨ q = 3) :
    n.factorization p = 1 := by
  have he := hp.factorization_pos_of_dvd hn.ne' hd
  have heq := eq_two_of_geom_two_three_smooth hp.one_lt (by omega : 1 < n.factorization p + 1)
    (fun q hq hqd => hs q hq (hqd.trans (geom_factorization_dvd_sigma hn hp hd)))
  omega

theorem sigma_three_pow_eq_one_or_two {n u : ℕ} (hn : 0 < n)
    (hpow : ArithmeticFunction.sigma 1 n = 3 ^ u) : n = 1 ∨ n = 2 := by
  have hdiv (p : ℕ) (hp : p.Prime) (hd : p ∣ n) : p = 2 ∧ n.factorization p = 1 := by
    have he := factorization_eq_one_of_sigma_two_three_smooth hn hp hd (by
      intro q hq hqd
      rw [hpow] at hqd
      exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
        (hq.dvd_of_dvd_pow hqd)))
    have hval := geom_factorization_dvd_sigma hn hp hd
    rw [he, geom_two, hpow] at hval
    constructor
    · by_contra hp2
      have hodd := hp.odd_of_ne_two hp2
      have h2 : 2 ∣ p + 1 := by
        obtain ⟨j, hj⟩ := hodd
        exact ⟨j + 1, by omega⟩
      have h23 := Nat.prime_two.dvd_of_dvd_pow (h2.trans hval)
      omega
    · exact he
  by_cases he : n = 1
  · exact Or.inl he
  · apply Or.inr
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd he
    obtain ⟨hp2, hf⟩ := hdiv p hp hd
    subst p
    apply Nat.factorization_inj hn.ne' (by decide : (2 : ℕ) ≠ 0)
    ext q
    by_cases hq : q = 2
    · subst q
      exact hf.trans (Nat.prime_two.factorization_self.symm)
    · have hnot : n.factorization q = 0 := by
        by_contra hq0
        have hmem : q ∈ n.primeFactors := by
          rw [← Nat.support_factorization, Finsupp.mem_support_iff]
          exact hq0
        exact hq (hdiv q (Nat.prime_of_mem_primeFactors hmem)
          (Nat.dvd_of_mem_primeFactors hmem)).1
      rw [Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq]
      exact hnot

theorem sigma_two_pow_prime_factor {n p u : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ n) (hpow : ArithmeticFunction.sigma 1 n = 2 ^ u) :
    n.factorization p = 1 ∧ ∃ j : ℕ, 2 ≤ j ∧ p + 1 = 2 ^ j := by
  have he := factorization_eq_one_of_sigma_two_three_smooth hn hp hd (by
    intro q hq hqd
    rw [hpow] at hqd
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      (hq.dvd_of_dvd_pow hqd)))
  have hval := geom_factorization_dvd_sigma hn hp hd
  rw [he, geom_two, hpow] at hval
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hval
  refine ⟨he, j, ?_, hj⟩
  by_contra hjlt
  have hp2 := hp.two_le
  interval_cases j <;> norm_num at hj <;> omega

/-- A finite product bound used for the tails of the abundancy products. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ 1) :
    1 - (∑ i ∈ s, f i) ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa := h a (Finset.mem_insert_self _ _)
    have hfs (i : ι) (hi : i ∈ s) := h i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => (hfs i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      1 - (f a + ∑ i ∈ s, f i) ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by
        nlinarith only [mul_nonneg hfa.1 hs]
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) :=
        mul_le_mul_of_nonneg_left (ih hfs) (sub_nonneg.mpr hfa.2)

private theorem finite_dyadic_sum_lt_half (s : Finset ℕ) (h : ∀ j ∈ s, 2 ≤ j) :
    (∑ j ∈ s, (1 / 2 : ℝ) ^ j) < 1 / 2 := by
  let t := s.image (fun j => j - 2)
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range t
  have heq : (∑ j ∈ t, (1 / 2 : ℝ) ^ (j + 2)) =
      (∑ j ∈ s, (1 / 2 : ℝ) ^ j) := by
    unfold t
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro j hj
      congr 1
      exact Nat.sub_add_cancel (h j hj)
    · intro a ha b hb hab
      change a - 2 = b - 2 at hab
      have haa := h a ha
      have hbb := h b hb
      omega
  rw [← heq]
  apply lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hN fun _ _ _ => by positivity)
  have he := geom_sum_mul_neg (1 / 2 : ℝ) N
  have hp : 0 < (1 / 2 : ℝ) ^ N := by positivity
  simp_rw [pow_add, ← Finset.sum_mul]
  norm_num at he ⊢
  linarith

/-- If the divisor sum is a power of 2, its abundancy is strictly less than 2. -/
theorem sigma_two_pow_lt_twice {n u : ℕ} (hn : 0 < n)
    (hpow : ArithmeticFunction.sigma 1 n = 2 ^ u) : ArithmeticFunction.sigma 1 n < 2 * n := by
  have hPrime (p : ℕ) (hp : p ∈ n.primeFactors) := sigma_two_pow_prime_factor hn
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hpow
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 1 := (hPrime p hp).1
  have hnprod : (∏ p ∈ n.primeFactors, p) = n := by
    have hprod := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    calc
      (∏ p ∈ n.primeFactors, p) = (∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hfac p hp, pow_one]
      _ = n := hprod
  have hsprod : ArithmeticFunction.sigma 1 n = ∏ p ∈ n.primeFactors, (p + 1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    simp only [mul_one]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hfac p hp]
    exact geom_two _
  have hex (p : { p // p ∈ n.primeFactors }) : ∃ j : ℕ, 2 ≤ j ∧ (p : ℕ) + 1 = 2 ^ j :=
    (hPrime p p.property).2
  choose j hj using hex
  have hj_inj : Function.Injective j := by
    intro p q hpq
    apply Subtype.ext
    have h := (hj p).2.trans (hpq ▸ (hj q).2.symm)
    omega
  let T := n.primeFactors.attach.image j
  have hT (i : ℕ) (hi : i ∈ T) : 2 ≤ i := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hi
    exact (hj p).1
  have hsum : (∑ p ∈ n.primeFactors, (1 / ((p : ℝ) + 1))) < (1 / 2 : ℝ) := by
    rw [← Finset.sum_attach]
    have heq : (∑ p ∈ n.primeFactors.attach, (1 / ((p : ℕ) + 1 : ℝ))) =
        (∑ i ∈ T, (1 / 2 : ℝ) ^ i) := by
      unfold T
      rw [Finset.sum_image hj_inj.injOn]
      apply Finset.sum_congr rfl
      intro p _
      have hcast : ((p : ℕ) : ℝ) + 1 = (2 : ℝ) ^ j p := by exact_mod_cast (hj p).2
      rw [hcast, one_div_pow]
    rw [heq]
    exact finite_dyadic_sum_lt_half T hT
  have hsum_prod := one_sub_sum_le_prod_one_sub n.primeFactors (fun p => 1 / ((p : ℝ) + 1))
    (fun p _ => ⟨by positivity, (div_le_one (by positivity)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) p])⟩)
  have hprod : (∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) + 1))) =
      (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) := by
    calc
      (∏ p ∈ n.primeFactors, (1 - 1 / ((p : ℝ) + 1))) =
          ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) + 1) := by
        apply Finset.prod_congr rfl
        intro p _
        field_simp
        ring
      _ = (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, hnprod, hsprod, Nat.cast_prod]
        norm_cast
  rw [hprod] at hsum_prod
  have h : (1 / 2 : ℝ) < (n : ℝ) / (ArithmeticFunction.sigma 1 n : ℝ) := by linarith
  have hsig : (0 : ℝ) < (ArithmeticFunction.sigma 1 n : ℝ) := by rw [hpow]; positivity
  have hc := (lt_div_iff₀ hsig).mp h
  have hc' : (ArithmeticFunction.sigma 1 n : ℝ) < 2 * (n : ℝ) := by linarith
  exact_mod_cast hc'

/-- For a power-of-six divisor sum, every prime divisor has exponent one. -/
theorem factorization_eq_one_of_sigma_six_pow {n u p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ n) (hpow : ArithmeticFunction.sigma 1 n = 6 ^ u) :
    n.factorization p = 1 := by
  apply factorization_eq_one_of_sigma_two_three_smooth hn hp hd
  intro q hq hqd
  rw [hpow] at hqd
  have h : q ∣ 2 * 3 := hq.dvd_of_dvd_pow hqd
  rcases hq.dvd_mul.mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h)

theorem factorization_two_le_one_of_sigma_six_pow {n u : ℕ} (hn : 0 < n)
    (hpow : ArithmeticFunction.sigma 1 n = 6 ^ u) : n.factorization 2 ≤ 1 := by
  by_cases hd : 2 ∣ n
  · exact (factorization_eq_one_of_sigma_six_pow hn Nat.prime_two hd hpow).le
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    decide

theorem odd_of_sigma_two_pow {n u : ℕ} (hn : 0 < n)
    (hpow : ArithmeticFunction.sigma 1 n = 2 ^ u) : Odd n := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro hd
  obtain ⟨_, j, hj, hp⟩ := sigma_two_pow_prime_factor hn Nat.prime_two hd hpow
  have h : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
  rw [← hp] at h
  omega

/-- For a squarefree integer, taking a divisor preserves divisibility of the divisor sums. -/
theorem sigma_dvd_of_factorization_eq_one {d n : ℕ} (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → n.factorization p = 1) :
    ArithmeticFunction.sigma 1 d ∣ ArithmeticFunction.sigma 1 n := by
  have hsub : d.primeFactors ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans hdn, hn.ne'⟩
  have hprod {m : ℕ} (hm : 0 < m)
      (hm1 : ∀ p ∈ m.primeFactors, m.factorization p = 1) :
      ArithmeticFunction.sigma 1 m = ∏ p ∈ m.primeFactors, (p + 1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
    simp only [mul_one]
    apply Finset.prod_congr rfl
    intro p hp
    rw [hm1 p hp]
    exact geom_two _
  have hn1 (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 1 :=
    hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hd1 (p : ℕ) (hp : p ∈ d.primeFactors) : d.factorization p = 1 := by
    have hu := (Nat.factorization_le_iff_dvd hd.ne' hn.ne').2 hdn p
    have hn' := hn1 p (hsub hp)
    have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hd.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  rw [hprod hd hd1, hprod hn hn1]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

theorem sigma_two_pow_of_dvd {d n u : ℕ} (hd : 0 < d) (hn : 0 < n) (hdn : d ∣ n)
    (hpow : ArithmeticFunction.sigma 1 n = 2 ^ u) :
    ∃ v, ArithmeticFunction.sigma 1 d = 2 ^ v := by
  have hsig := sigma_dvd_of_factorization_eq_one hd hn hdn
    (fun p hp hpn => (sigma_two_pow_prime_factor hn hp hpn hpow).1)
  rw [hpow] at hsig
  obtain ⟨v, _, hval⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsig
  exact ⟨v, hval⟩

end A234519

open scoped BigOperators
open Finset Nat
namespace A234519

private theorem floor_half_le (p n : ℕ) (hp : 0 < p) (hpn : p ≤ n) :
    n ≤ 2 * p * (n / p) := by
  have hd : 0 < n / p := Nat.div_pos hpn hp
  have h₁ := Nat.mod_add_div n p
  have h₂ := Nat.mod_lt n hp
  have h₃ : p ≤ p * (n / p) := by
    simpa using Nat.mul_le_mul_left p hd
  calc
    n = n % p + p * (n / p) := h₁.symm
    _ ≤ p + p * (n / p) := Nat.add_le_add_right h₂.le _
    _ ≤ 2 * p * (n / p) := by rw [Nat.mul_assoc, two_mul]; omega

private theorem floor_le_factorial_factorization {p n : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    n / p ≤ n.factorial.factorization p := by
  have hlog : 0 < Nat.log p n := Nat.log_pos hp.one_lt hpn
  rw [Nat.factorization_factorial hp (Nat.lt_succ_self (Nat.log p n))]
  simpa only [pow_one] using
    (Finset.single_le_sum (f := fun i : ℕ => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Finset.Ico 1 (Nat.log p n + 1) from Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))

private theorem sum_factorial_log {n : ℕ} :
    (∑ p ∈ (n + 1).primesBelow, (n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) =
      Real.log (n.factorial : ℝ) := by
  have hs : n.factorial.primeFactors ⊆ (n + 1).primesBelow := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by have := (hpp.dvd_factorial.mp hpd); omega, hpp⟩
  have hs0 (p : ℕ) (hp : p ∉ n.factorial.primeFactors) :
      n.factorial.factorization p = 0 := by
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    exact hp
  rw [← Finset.sum_subset hs (fun p _ hp => by simp [hs0 p hp])]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization n.factorial_ne_zero]
  push_cast
  rw [Real.log_prod]
  · simp only [Real.log_pow]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem weightedPrimeSum_le (n : ℕ) (hn : 2 ≤ n) :
    (∑ p ∈ (n + 1).primesBelow, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
      4 * Real.log (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog :
      Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos n)
    exact_mod_cast Nat.factorial_le_pow n
  have hterm (p : ℕ) (hp : p ∈ (n + 1).primesBelow) :
      (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
        4 * ((n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) := by
    obtain ⟨hpn, hprime⟩ := Nat.mem_primesBelow.mp hp
    have hpn' : p ≤ n := by omega
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hpR' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hfloorN := (floor_half_le p n hprime.pos hpn').trans <|
      Nat.mul_le_mul_left _ (floor_le_factorial_factorization hprime hpn')
    have hfloor : (n : ℝ) ≤ 2 * (p : ℝ) * (n.factorial.factorization p : ℝ) := by
      exact_mod_cast hfloorN
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hpR').2
    have hquad : (n : ℝ) ≤ 4 * ((p : ℝ) - 1) * (n.factorial.factorization p : ℝ) :=
      hfloor.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    have hfinal := mul_le_mul_of_nonneg_right hquad hlogp
    convert hfinal using 1 <;> ring
  apply (mul_le_mul_iff_right₀ hnR).1
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ (n + 1).primesBelow, 4 * ((n.factorial.factorization p : ℝ) * Real.log (p : ℝ)) :=
      Finset.sum_le_sum hterm
    _ = 4 * Real.log (n.factorial : ℝ) := by rw [← Finset.mul_sum, sum_factorial_log]
    _ ≤ (n : ℝ) * (4 * Real.log (n : ℝ)) := by linarith

private theorem shiftedProduct_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    (∏ p ∈ (n + 1).primesBelow, (1 - (p : ℝ) ^ (-1 - t))⁻¹) ≤ 1 + t⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun p => (p : ℝ) ^ (-1 - t)
      map_one' := by simp
      map_mul' := by
        intro a b
        push_cast
        exact Real.mul_rpow (by positivity) (by positivity) }
  have hpow : -1 - t < (-1 : ℝ) := by linarith
  have hf : Summable f := Real.summable_nat_rpow.mpr hpow
  have hnon (p : ℕ) : 0 ≤ f p := Real.rpow_nonneg (by positivity) _
  change (∏ p ∈ (n + 1).primesBelow, (1 - f p)⁻¹) ≤ _
  rw [EulerProduct.prod_primesBelow_geometric_eq_tsum_smoothNumbers hf]
  refine (Summable.tsum_subtype_le _ _ hnon hf).trans ?_
  have htail : (∑' j : ℕ, (↑(j + 1 + 1 : ℕ) : ℝ) ^ (-1 - t : ℝ)) ≤ t⁻¹ := by
    have hant : AntitoneOn (fun x : ℝ => x ^ (-1 - t : ℝ)) (Set.Ici (↑(1 : ℕ) : ℝ)) := by
      intro x hx y _ hxy
      have hx' : (1 : ℝ) ≤ x := by simpa using hx
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by linarith)
    have hpos : (0 : ℝ) < ↑(1 : ℕ) := by norm_num
    have h := hant.tsum_comp_add_le_integral 1
      (integrableOn_Ioi_rpow_of_lt hpow hpos)
      (fun x hx => Real.rpow_nonneg ((le_of_lt (Set.mem_Ioi.mp hx)).trans' hpos.le) _)
    rw [integral_Ioi_rpow_of_lt hpow hpos] at h
    refine h.trans_eq ?_
    rw [Nat.cast_one, Real.one_rpow, show (-1 - t + 1 : ℝ) = -t by ring]
    field_simp
  rw [hf.tsum_eq_zero_add]
  have hf' : Summable (fun j => f (j + 1)) := (summable_nat_add_iff 1).2 hf
  rw [hf'.tsum_eq_zero_add]
  simpa [f, Real.zero_rpow (by linarith : -1 - t ≠ 0)] using add_le_add_left htail (1 : ℝ)

private theorem product_term_le {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) :
    (1 - p⁻¹)⁻¹ ≤ (1 - p ^ (-1 - t))⁻¹ * Real.exp (t * (Real.log p / (p - 1))) := by
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hpinv : 0 < 1 - p⁻¹ := by
    have h := (inv_lt_one₀ hp0).2 (by linarith : 1 < p)
    linarith
  have hpr : 0 < 1 - p ^ (-1 - t) := by
    have h := Real.rpow_lt_one_of_one_lt_of_neg (by linarith : 1 < p) (by linarith : -1 - t < 0)
    linarith
  have hpw : p ^ (-1 - t) = p⁻¹ * Real.exp (-(t * Real.log p)) := by
    rw [sub_eq_add_neg, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_def_of_pos hp0]
    congr 2
    ring
  have hsub : 1 - p ^ (-1 - t) ≤ (1 - p⁻¹) * (1 + t * (Real.log p / (p - 1))) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t * Real.log p)))
      (inv_nonneg.mpr hp0.le)
    rw [hpw]
    calc
      _ ≤ 1 - p⁻¹ * (-(t * Real.log p) + 1) := sub_le_sub_left h _
      _ = _ := by field_simp [hp0.ne', hpm.ne']; ring
  have hex : 1 + t * (Real.log p / (p - 1)) ≤ Real.exp (t * (Real.log p / (p - 1))) := by
    simpa only [add_comm] using Real.add_one_le_exp (t * (Real.log p / (p - 1)))
  have hcomp := hsub.trans (mul_le_mul_of_nonneg_left hex hpinv.le)
  have hd : 1 / (1 - p⁻¹) ≤ Real.exp (t * (Real.log p / (p - 1))) / (1 - p ^ (-1 - t)) :=
    (div_le_div_iff₀ hpinv hpr).2 (by simpa only [one_mul, mul_comm] using hcomp)
  simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hd

theorem primeProduct_le (n : ℕ) (hn : 2 ≤ n) :
    (∏ p ∈ (n + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      3 + 12 * Real.log (n : ℝ) := by
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  let t := (4 * Real.log (n : ℝ))⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hsum : t * (∑ p ∈ (n + 1).primesBelow, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (weightedPrimeSum_le n hn) ht.le).trans ?_
    dsimp [t]
    rw [inv_mul_cancel₀ (by positivity)]
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have ht' : t⁻¹ = 4 * Real.log (n : ℝ) := inv_inv _
  calc
    _ ≤ ∏ p ∈ (n + 1).primesBelow,
        (1 - (p : ℝ) ^ (-1 - t))⁻¹ * Real.exp (t * (Real.log p / ((p : ℝ) - 1))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hpp : (1 : ℝ) < p := by
          exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
        exact inv_nonneg.mpr (sub_nonneg.mpr ((inv_le_one₀ (by linarith)).2 hpp.le))
      · intro p hp
        exact product_term_le (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le) ht.le
    _ = (∏ p ∈ (n + 1).primesBelow, (1 - (p : ℝ) ^ (-1 - t))⁻¹) *
        Real.exp (t * (∑ p ∈ (n + 1).primesBelow, Real.log (p : ℝ) / ((p : ℝ) - 1))) := by
      rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    _ ≤ (1 + t⁻¹) * 3 := by
      exact mul_le_mul (shiftedProduct_le n ht) ((Real.exp_le_exp.mpr hsum).trans he)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by rw [ht']; ring

theorem primeProduct_real_le (x : ℝ) (hx : 2 ≤ x) :
    (∏ p ∈ (⌊x⌋₊ + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹) ≤
      3 + 12 * Real.log x := by
  have hn : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hn0 : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
  have hlog := Real.log_le_log hn0 (Nat.floor_le (by linarith : 0 ≤ x))
  exact (primeProduct_le ⌊x⌋₊ hn).trans (by linarith)

end A234519

open scoped BigOperators ArithmeticFunction
namespace A234519

theorem one_sub_sum_le_prod {α : Type*} (s : Finset α) (t : α → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ t i) (h1 : ∀ i ∈ s, t i ≤ 1) :
    1 - ∑ i ∈ s, t i ≤ ∏ i ∈ s, (1 - t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have h0x : 0 ≤ t x := h0 x (by simp)
    have h1x : t x ≤ 1 := h1 x (by simp)
    have ht : 0 ≤ ∑ i ∈ s, t i := Finset.sum_nonneg fun i hi => h0 i (by simp [hi])
    have h := ih (fun i hi => h0 i (by simp [hi])) (fun i hi => h1 i (by simp [hi]))
    have hmul := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1x)
    have hcross := mul_nonneg h0x ht
    nlinarith

theorem tail_product_bound {s : Finset ℕ} {T : ℝ} (h : ∀ p ∈ s, 1 < p)
    (hT : ∑ p ∈ s, (p : ℝ)⁻¹ ≤ T) (hT1 : T < 1) :
    (∏ p ∈ s, (p : ℝ) / (p - 1)) ≤ (1 - T)⁻¹ := by
  have hp (p) (hp : p ∈ s) : (1 : ℝ) < p := by exact_mod_cast h p hp
  have he (p) (hp' : p ∈ s) : (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hpos : (0 : ℝ) < p := (by norm_num : (0 : ℝ) < 1).trans (hp p hp')
    have hsub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (hp p hp')
    have hden : 1 - (p : ℝ)⁻¹ ≠ 0 := by
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ (hp p hp'))).ne'
    field_simp
  calc
    (∏ p ∈ s, (p : ℝ) / (p - 1)) = (∏ p ∈ s, (1 - (p : ℝ)⁻¹))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl he
    _ ≤ (1 - T)⁻¹ := by
      apply inv_anti₀ (sub_pos.mpr hT1)
      refine le_trans (sub_le_sub_left hT 1) ?_
      apply one_sub_sum_le_prod
      · intro p _
        positivity
      · intro p hp'
        exact (inv_lt_one_of_one_lt₀ (hp p hp')).le

theorem abundancy_lt_prime_product {b : ℕ} (hb1 : 1 < b) :
    (sigma b : ℝ) / b < ∏ p ∈ b.primeFactors, (p : ℝ) / (p - 1) := by
  have hb : b ≠ 0 := by omega
  have hs : sigma b = ∏ p ∈ b.primeFactors, ∑ i ∈ Finset.range (b.factorization p + 1), p ^ i := by
    simpa [sigma, ArithmeticFunction.sigma_one_apply] using
      (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (k := 1) hb)
  have hc : (b : ℝ) = ∏ p ∈ b.primeFactors, (p : ℝ) ^ b.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hb
  push_cast [hs]
  rw [hc, ← Finset.prod_div_distrib]
  refine Finset.prod_lt_prod_of_nonempty ?_ ?_ (Nat.nonempty_primeFactors.mpr hb1)
  · intro p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hsum : 0 < ∑ i ∈ Finset.range (b.factorization p + 1), (p : ℝ) ^ i := by
      have h := Finset.single_le_sum (f := fun i : ℕ => (p : ℝ) ^ i)
        (fun i _ => pow_nonneg hp0.le i) (Finset.mem_range.mpr (Nat.zero_lt_succ (b.factorization p)))
      rw [pow_zero] at h
      exact zero_lt_one.trans_le h
    exact div_pos hsum (pow_pos hp0 _)
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
    have hd : (0 : ℝ) < (p : ℝ) ^ b.factorization p := pow_pos (by linarith) _
    have hd' : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    apply (div_lt_div_iff₀ hd hd').mpr
    rw [geom_sum_mul, pow_succ]
    linarith

theorem prime_ratio_eq_inv (p : ℕ) (hp : 1 < p) :
    (p : ℝ) / (p - 1) = (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := (by norm_num : (0 : ℝ) < 1).trans hp'
  have hsub : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp'
  field_simp

theorem all_prime_head_tail_bound {b X : ℕ} (hb : 1 < b) {T : ℝ} (hT : T < 1)
    (htail : ∑ p ∈ b.primeFactors.filter (fun p => ¬ p ≤ X), (p : ℝ)⁻¹ ≤ T) :
    (sigma b : ℝ) / b <
      (∏ p ∈ (X + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹) / (1 - T) := by
  classical
  let L := b.primeFactors.filter (fun p => p ≤ X)
  let H := b.primeFactors.filter (fun p => ¬ p ≤ X)
  let f (p : ℕ) := (p : ℝ) / (p - 1)
  have hsplit : (∏ p ∈ L, f p) * (∏ p ∈ H, f p) = ∏ p ∈ b.primeFactors, f p :=
    Finset.prod_filter_mul_prod_filter_not b.primeFactors (fun p => p ≤ X) f
  have hL : L ⊆ (X + 1).primesBelow := by
    intro p hp
    obtain ⟨hp', hX⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hX, Nat.prime_of_mem_primeFactors hp'⟩
  have hhead : (∏ p ∈ L, f p) ≤ ∏ p ∈ (X + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc
      _ ≤ ∏ p ∈ (X + 1).primesBelow, f p := by
        have hf (p) (hp : p ∈ (X+1).primesBelow) : 1 ≤ f p := by
          have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
          exact (le_div_iff₀ (sub_pos.mpr hp')).mpr (by linarith)
        exact Finset.prod_le_prod_of_subset_of_one_le hL
          (fun p hp => zero_le_one.trans (hf p (hL hp))) (fun p hp _ => hf p hp)
      _ = _ := Finset.prod_congr rfl fun p hp => prime_ratio_eq_inv p (Nat.mem_primesBelow.mp hp).2.one_lt
  have hH (p) (hp : p ∈ H) : 1 < p :=
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt
  have htail' : (∏ p ∈ H, f p) ≤ (1 - T)⁻¹ := tail_product_bound hH htail hT
  have hfH : 0 ≤ ∏ p ∈ H, f p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (1 : ℝ) < p := by exact_mod_cast hH p hp
    have : (0 : ℝ) < p - 1 := by linarith
    dsimp [f]
    positivity
  have hprod_pos : 0 ≤ ∏ p ∈ (X + 1).primesBelow, (1 - (p : ℝ)⁻¹)⁻¹ := by
    apply Finset.prod_nonneg
    intro p hp
    rw [← prime_ratio_eq_inv p (Nat.mem_primesBelow.mp hp).2.one_lt]
    have hp' : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.one_lt
    have : (0 : ℝ) < p - 1 := by linarith
    positivity
  calc
    (sigma b : ℝ) / b < ∏ p ∈ b.primeFactors, f p := abundancy_lt_prime_product hb
    _ = (∏ p ∈ L, f p) * (∏ p ∈ H, f p) := hsplit.symm
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul hhead htail' hfH hprod_pos
end A234519

open scoped BigOperators
open Finset Nat
namespace A234519

private theorem twoPow_card_primeFactors_le {n : ℕ} (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n := by
  calc
    _ = ∏ p ∈ n.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_le_prod (fun _ _ => by omega) (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ _ := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem oddClassCount_le_log {c : ℕ} (hc : 0 < c) (R : Finset ℕ)
    (hR : R ⊆ c.primeFactors.biUnion (fun q => (q - 1).primeFactors)) :
    R.card ≤ Nat.log 2 c := by
  classical
  have hc' : c ≠ 0 := by omega
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    _ ≤ (2 : ℕ) ^ ((c.primeFactors.biUnion fun q => (q - 1).primeFactors).card) :=
      pow_le_pow_right₀ (by decide) (Finset.card_le_card hR)
    _ ≤ (2 : ℕ) ^ (∑ q ∈ c.primeFactors, (q - 1).primeFactors.card) :=
      pow_le_pow_right₀ (by decide) Finset.card_biUnion_le
    _ = ∏ q ∈ c.primeFactors, (2 : ℕ) ^ (q - 1).primeFactors.card := by
      rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ q ∈ c.primeFactors, q :=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun q hq => by
        have hprime := (Nat.mem_primeFactors.mp hq).1.two_le
        exact (twoPow_card_primeFactors_le (by omega : 0 < q - 1)).trans (Nat.sub_le ..))
    _ ≤ _ := Nat.le_of_dvd hc (Nat.prod_primeFactors_dvd c)

theorem oddClassProduct_le_base {c r : ℕ} (hc : 0 < c) (hr : 3 ≤ r) (Q : Finset ℕ)
    (hQ : Q ⊆ c.primeFactors) (hq : ∀ q ∈ Q, 2 * r + 1 ≤ q) :
    (∏ q ∈ Q, (1 + 3 * ((r : ℝ)-1) / (Nat.log 2 q : ℝ))) ≤ c := by
  have hnon (q : ℕ) (hm : q ∈ Q) :
      0 ≤ 1 + 3 * ((r : ℝ)-1) / (Nat.log 2 q : ℝ) := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    positivity
  calc
    _ ≤ ∏ q ∈ Q, (q : ℝ) := Finset.prod_le_prod hnon (by
      intro q hmem
      have hqq := hq q hmem
      have hlog : 2 ≤ Nat.log 2 q :=
        Nat.le_log_of_pow_le (by decide) (by omega)
      have hlogR : (2 : ℝ) ≤ Nat.log 2 q := by exact_mod_cast hlog
      have hqR : (2 : ℝ) * r + 1 ≤ q := by exact_mod_cast hqq
      have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr
      have hdiv : 3 * ((r : ℝ) - 1) / (Nat.log 2 q : ℝ) ≤ 3 * ((r : ℝ) - 1) / 2 :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hlogR
      linarith)
    _ ≤ ∏ q ∈ c.primeFactors, (q : ℝ) :=
      Finset.prod_le_prod_of_subset_of_one_le hQ (fun _ _ => by positivity) (fun q hq _ => by
        exact_mod_cast (Nat.mem_primeFactors.mp hq).1.one_lt.le)
    _ ≤ c := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hc (Nat.prod_primeFactors_dvd c)

/-- For an odd prime index (r), an associated prime divisor (q) is at
least (2r+1), since (q-1) is even and divisible by (r). -/
theorem two_mul_add_one_le_of_odd_dvd_sub_one {r q : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hq : q.Prime) (hd : r ∣ q - 1) : 2 * r + 1 ≤ q := by
  obtain ⟨j, hj⟩ := hd
  have hj0 : 0 < j := by
    by_contra! h
    have hz : j = 0 := by omega
    rw [hz, mul_zero] at hj
    have := hq.two_le
    omega
  have hq2 : q ≠ 2 := by
    intro he
    subst q
    have hm : r ≤ r * j := by simpa using Nat.mul_le_mul_left r hj0
    omega
  have hjo : j ≠ 1 := by
    intro he
    rw [he, mul_one] at hj
    obtain ⟨a, ha⟩ := hr.odd_of_ne_two (by omega)
    obtain ⟨b, hb⟩ := hq.odd_of_ne_two hq2
    omega
  have hj2 : 2 ≤ j := by omega
  have hineq := Nat.mul_le_mul_left r hj2
  rw [Nat.mul_comm r 2] at hineq
  omega

theorem oddPrimeClassProduct_le_base {c r : ℕ} (hc : 0 < c) (hr : r.Prime)
    (hr3 : 3 ≤ r) (Q : Finset ℕ) (hQ : Q ⊆ c.primeFactors)
    (hq : ∀ q ∈ Q, r ∣ q - 1) :
    (∏ q ∈ Q, (1 + 3 * ((r : ℝ)-1) / (Nat.log 2 q : ℝ))) ≤ c :=
  oddClassProduct_le_base hc hr3 Q hQ fun q hmem =>
    two_mul_add_one_le_of_odd_dvd_sub_one hr hr3 (Nat.mem_primeFactors.mp (hQ hmem)).1 (hq q hmem)
private theorem prod_single_bonus_le (S : Finset ℕ) (q : ℕ) (b : ℝ) (hb : 1 ≤ b) :
    (∏ i ∈ S, if i = q then b else 1) ≤ b := by
  by_cases h : q ∈ S
  · rw [Finset.prod_eq_single_of_mem q h]
    · simp
    · intro i _ hi
      simp [hi]
  · have heq : (∏ i ∈ S, if i = q then b else 1) = 1 := by
      exact Finset.prod_eq_one (fun i hi => by
        have hn : i ≠ q := by intro he; subst i; contradiction
        simp [hn])
    rw [heq]
    exact hb

theorem evenClassProduct_le_base {c : ℕ} (hc : 0 < c) :
    (∏ q ∈ c.primeFactors, (1 + (3 : ℝ) / (Nat.log 2 q : ℝ))) ≤ (8/3 : ℝ) * c := by
  let f (q : ℕ) := if q = 2 then (2 : ℝ) else 1
  let g (q : ℕ) := if q = 3 then (4/3 : ℝ) else 1
  have hterm (q : ℕ) (hq : q ∈ c.primeFactors) :
      1 + (3 : ℝ) / (Nat.log 2 q : ℝ) ≤ (q : ℝ) * f q * g q := by
    have hprime := (Nat.mem_primeFactors.mp hq).1.two_le
    by_cases h2 : q = 2
    · subst q; norm_num [f, g, show Nat.log 2 2 = 1 by decide]
    by_cases h3 : q = 3
    · subst q; norm_num [f, g, show Nat.log 2 3 = 1 by decide]
    have hq4 : (4 : ℝ) ≤ q := by exact_mod_cast (by omega : 4 ≤ q)
    have hlog : 1 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by simpa using hprime)
    have hlogR : (1 : ℝ) ≤ Nat.log 2 q := by exact_mod_cast hlog
    have hdiv : (3 : ℝ) / (Nat.log 2 q : ℝ) ≤ 3 / 1 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlogR
    simp [f, g, h2, h3]
    linarith
  have hf (q : ℕ) : 0 ≤ f q := by dsimp [f]; split <;> norm_num
  have hg (q : ℕ) : 0 ≤ g q := by dsimp [g]; split <;> norm_num
  have hqprod : (∏ q ∈ c.primeFactors, (q : ℝ)) ≤ c := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hc (Nat.prod_primeFactors_dvd c)
  calc
    _ ≤ ∏ q ∈ c.primeFactors, (q : ℝ) * f q * g q :=
      Finset.prod_le_prod (fun _ _ => by positivity) hterm
    _ ≤ (c : ℝ) * 2 * (4/3 : ℝ) := by
      simp only [Finset.prod_mul_distrib]
      exact mul_le_mul (mul_le_mul hqprod (prod_single_bonus_le _ _ _ (by norm_num))
        (Finset.prod_nonneg (fun _ _ => hf _)) (by positivity))
        (prod_single_bonus_le _ _ _ (by norm_num)) (Finset.prod_nonneg (fun _ _ => hg _)) (by positivity)
    _ = _ := by ring

/-- If each odd class contributes at most (2c), the class count and the even
class estimate give a uniform tail bound at (X=c^4). -/
theorem highClassTailBound {c : ℕ} (hc : 0 < c) (R : Finset ℕ)
    (hR : R ⊆ c.primeFactors.biUnion (fun q => (q - 1).primeFactors))
    (W : ℕ → ℝ) {E T : ℝ} (hE : E ≤ (8/3 : ℝ) * c)
    (hW : ∀ r ∈ R, W r ≤ 2 * (c : ℝ))
    (hT : T ≤ (2 / (c : ℝ)^2) * (E + ∑ r ∈ R, W r)) :
    T ≤ (2 / (c : ℝ)) * (8/3 + 2 * ((Nat.log 2 c : ℕ) + 1 : ℝ)) := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hcard : (R.card : ℝ) ≤ (Nat.log 2 c : ℝ) := by
    exact_mod_cast oddClassCount_le_log hc R hR
  have hsum : (∑ r ∈ R, W r) ≤ (Nat.log 2 c : ℝ) * (2 * (c : ℝ)) :=
    (Finset.sum_le_sum hW).trans (by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity))
  apply hT.trans
  calc
    _ ≤ (2 / (c : ℝ)^2) * ((8/3 : ℝ) * c + (Nat.log 2 c : ℝ) * (2 * (c : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add hE hsum) (by positivity)
    _ = (2 / (c : ℝ)) * (8/3 + 2 * (Nat.log 2 c : ℝ)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
/-- For (cge1024), the large-prime reciprocal sum is below (1/20)
as soon as the uniform class estimate is available. -/
theorem highTail_lt_twentieth {c : ℕ} (hc : 1024 ≤ c) {T : ℝ}
    (hT : T ≤ (2 / (c : ℝ)) * (8/3 + 2 * ((Nat.log 2 c : ℕ) + 1 : ℝ))) :
    T < 1/20 := by
  let k := Nat.log 2 c
  have hk : 10 ≤ k := Nat.le_log_of_pow_le (by decide) hc
  have hck : (2 : ℝ) ^ k ≤ c := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : c ≠ 0)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have htail_nat := dyadic_tail_constants hk
  have htail : (40 : ℝ) * (8 + 6 * ((k : ℝ) + 1)) < 3 * (2 : ℝ) ^ k := by exact_mod_cast htail_nat
  apply hT.trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hc0]
  change 2 * (8 / 3 + 2 * ((k : ℝ) + 1)) < 1 / 20 * (c : ℝ)
  linarith

/-- Assemble the head and tail bounds into the required large-base cutoff. -/
theorem highBaseCutoff {c : ℕ} (hc : 1024 ≤ c) {T I : ℝ}
    (hT : T ≤ (2 / (c : ℝ)) * (8/3 + 2 * ((Nat.log 2 c : ℕ) + 1 : ℝ)))
    (hI : ∀ h : T < 1,
      I ≤ ((c ^ 4 + 1).primesBelow.prod (fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)) / (1 - T)) :
    I < 2 * (c : ℝ) / 3 := by
  let k := Nat.log 2 c
  have hk : 10 ≤ k := Nat.le_log_of_pow_le (by decide) hc
  have hck : (2 : ℝ) ^ k ≤ c := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : c ≠ 0)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcK : Real.log (c : ℝ) < (k : ℝ) + 1 := by
    have hlt : (c : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) c
    have hlog := Real.log_lt_log hc0 hlt
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    have h2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh
      exact hh
    have hk' : (0 : ℝ) ≤ k := by positivity
    exact hlog.trans_le (by
      have hh := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (k : ℝ) + 1)
      simpa only [mul_one] using hh)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast (by omega : 1 ≤ c)
  have hT' : T < 1/20 := highTail_lt_twentieth hc hT
  have hhead_nat := dyadic_head_constants hk
  have hhead : (60 : ℝ) * (3 + 48*((k : ℝ)+1)) < 38 * (2 : ℝ)^k := by exact_mod_cast hhead_nat
  have hT1 : T < 1 := by linarith
  have hhead_bound : ((c ^ 4 + 1).primesBelow.prod (fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)) ≤
      3 + 48 * Real.log (c : ℝ) := by
    have hpow : 2 ≤ c ^ 4 := by
      exact (by decide : 2 ≤ 1024 ^ 4).trans (pow_le_pow_left₀ (by decide) hc _)
    have h := primeProduct_le (c ^ 4) hpow
    rw [Nat.cast_pow, Real.log_pow] at h
    exact h.trans (by norm_num; linarith)
  calc
    I ≤ ((c ^ 4 + 1).primesBelow.prod (fun p : ℕ => (1 - (p : ℝ)⁻¹)⁻¹)) / (1 - T) := hI hT1
    _ ≤ (3 + 48 * Real.log (c : ℝ)) / (1 - T) :=
      div_le_div_of_nonneg_right hhead_bound (by linarith)
    _ ≤ (3 + 48 * Real.log (c : ℝ)) / (19/20) := by
      apply div_le_div_of_nonneg_left (by have := Real.log_nonneg hc1; linarith)
        (by norm_num) (by linarith)
    _ < 2 * (c : ℝ) / 3 := by
      rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 19/20)]
      linarith

end A234519

open scoped BigOperators
namespace A234519

theorem smoothPowSum_le_box (M Q : Finset ℕ) (cap : ℕ → ℕ) (t : ℝ)
    (hpos : ∀ m ∈ M, m ≠ 0)
    (hs : ∀ m ∈ M, m.primeFactors ⊆ Q)
    (hcap : ∀ m ∈ M, ∀ q ∈ Q, m.factorization q ≤ cap q) :
    ∑ m ∈ M, (m : ℝ) ^ t ≤
      ∏ q ∈ Q, ∑ i ∈ Finset.range (cap q + 1), ((q : ℝ) ^ t) ^ i := by
  classical
  let code (m : ℕ) (q : ℕ) (_ : q ∈ Q) := m.factorization q
  let w (a : (q : ℕ) → q ∈ Q → ℕ) : ℝ :=
    ∏ q ∈ Q.attach, ((q.1 : ℝ) ^ t) ^ a q.1 q.2
  have hw (m : ℕ) (hm : m ∈ M) : (m : ℝ) ^ t = w (code m) := by
    have hprod : ∏ q ∈ Q, q ^ m.factorization q = m := by
      calc
        _ = ∏ q ∈ m.primeFactors, q ^ m.factorization q := by
          symm
          apply Finset.prod_subset (hs m hm)
          intro q _ hq
          have hz : m.factorization q = 0 := by
            rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hq
          simp [hz]
        _ = m := Nat.prod_factorization_pow_eq_self (hpos m hm)
    calc
      (m : ℝ) ^ t = ((∏ q ∈ Q, q ^ m.factorization q : ℕ) : ℝ) ^ t := by rw [hprod]
      _ = ∏ q ∈ Q, ((q : ℝ) ^ t) ^ m.factorization q := by
        push_cast
        rw [← Real.finsetProd_rpow _ _ (by intros; positivity) _]
        apply Finset.prod_congr rfl
        intro q _
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul (by positivity),
          Real.rpow_natCast]
      _ = w (code m) := by
        unfold w code
        exact (Finset.prod_attach _ _).symm
  have hcode : Set.InjOn code ↑M := by
    intro m hm n hn h
    apply Nat.factorization_inj (hpos m hm) (hpos n hn)
    ext q
    by_cases hq : q ∈ Q
    · exact congrFun (congrFun h q) hq
    · have hzero (k : ℕ) (hk : k ∈ M) : k.factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact fun h => hq (hs k hk h)
      rw [hzero m hm, hzero n hn]
  have hsub : M.image code ⊆ Q.pi (fun q => Finset.range (cap q + 1)) := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_pi]
    intro q hq
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hcap m hm q hq))
  calc
    _ = ∑ m ∈ M, w (code m) := Finset.sum_congr rfl hw
    _ = ∑ a ∈ M.image code, w a := (Finset.sum_image hcode).symm
    _ ≤ ∑ a ∈ Q.pi (fun q => Finset.range (cap q + 1)), w a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold w; positivity
    _ = _ := (Finset.prod_sum Q (fun q => Finset.range (cap q + 1))
      (fun q i => ((q : ℝ) ^ t) ^ i)).symm

theorem classWeightGeomBound (q : ℕ) (e : ℕ) (hq : 2 ≤ q) (he : 0 < e)
    (j : ℕ) (hj : 0 < j) (hjq : 2 ^ j ≤ q) (cap : ℕ) :
    (∑ i ∈ Finset.range (cap + 1), ((q : ℝ) ^ (-(1 : ℝ) / (2 * e))) ^ i)
      ≤ 1 + (3 * e : ℝ) / j := by
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have he0 : 0 < (e : ℝ) := by exact_mod_cast he
  have hj0 : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlog2 : 2 / 3 ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlogq : (j : ℝ) * (2 / 3) ≤ Real.log q := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ)^j)
      (by exact_mod_cast hjq : (2 : ℝ)^j ≤ q)
    rw [Real.log_pow] at h
    nlinarith
  let x := Real.log q / (2 * e)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hx : 0 < x := by
    exact div_pos (Real.log_pos hq1) (by positivity)
  have hbase : (q : ℝ) ^ (-(1 : ℝ) / (2 * e)) = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hq0]
    congr 1
    unfold x
    ring
  have hb0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hb1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  rw [hbase]
  calc
    _ ≤ (1 - Real.exp (-x))⁻¹ := by
      rw [← tsum_geometric_of_lt_one hb0 hb1]
      exact (summable_geometric_of_lt_one hb0 hb1).sum_le_tsum _ (by intros; positivity)
    _ = 1 + (Real.exp x - 1)⁻¹ := by
      rw [Real.exp_neg]
      have h1 : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
      field_simp [Real.exp_ne_zero, sub_ne_zero.mpr h1.ne']
      ring
    _ ≤ 1 + x⁻¹ := by
      gcongr
      linarith [Real.add_one_le_exp x]
    _ ≤ _ := by
      gcongr
      rw [← one_div]
      apply (div_le_div_iff₀ hx hj0).2
      unfold x
      field_simp
      nlinarith

private theorem classTermBound (p f e : ℕ) (B : ℝ) (hB : 0 < B) (hp : B ^ 2 ≤ p)
    (hf0 : 0 < f) (hf : f ≤ 2 * p ^ e) (he : 0 < e) :
    (1 : ℝ) / p ≤ (2 / B) * (f : ℝ) ^ (-(1 : ℝ) / (2 * e)) := by
  have hp0 : 0 < (p : ℝ) := (sq_pos_of_pos hB).trans_le hp
  have hfR : 0 < (f : ℝ) := by exact_mod_cast hf0
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  let t : ℝ := 1 / (2 * e)
  have ht : 0 < t := by unfold t; positivity
  have hsmall : (f : ℝ) ≤ (2 * (p : ℝ)) ^ e := by
    have htwo : (2 : ℝ) ≤ 2 ^ e := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ e))
    rw [mul_pow]
    exact (by exact_mod_cast hf : (f : ℝ) ≤ 2 * (p : ℝ)^e) |>.trans
      (mul_le_mul_of_nonneg_right htwo (by positivity))
  have hsqrt : (f : ℝ) ^ t ≤ Real.sqrt (2 * (p : ℝ)) := by
    have h := Real.rpow_le_rpow hfR.le hsmall ht.le
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    have ht' : (e : ℝ) * t = 1 / 2 := by
      unfold t
      field_simp
    simpa [ht', Real.sqrt_eq_rpow] using h
  have hsqrt' : Real.sqrt (2 * (p : ℝ)) ≤ 2 * p / B := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos hB)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * (p : ℝ) by positivity)]
  have htpos : 0 < (f : ℝ) ^ t := Real.rpow_pos_of_pos hfR _
  have hneg : -(1 : ℝ) / (2 * e) = -t := by unfold t; ring
  rw [hneg, Real.rpow_neg hfR.le, ← div_eq_mul_inv]
  apply (le_div_iff₀ htpos).mpr
  rw [one_div, inv_mul_eq_div]
  apply (div_le_iff₀ hp0).mpr
  simpa [mul_div_right_comm] using hsqrt.trans hsqrt'

/-- The large-prime estimate for one class, including finitely many optional factors with
exponent at most one. For the divisor-sum problem the optional set is empty or a singleton. -/
theorem singleClassTail (P Q R : Finset ℕ) (f : ℕ → ℕ) (e : ℕ) (B : ℝ)
    (j : ℕ → ℕ) (hB : 0 < B) (he : 0 < e) (hQR : Disjoint Q R)
    (hQ : ∀ q ∈ Q, 2 ≤ q ∧ 0 < j q ∧ 2 ^ j q ≤ q)
    (hR : ∀ q ∈ R, 2 ≤ q)
    (hinj : Set.InjOn f ↑P)
    (hlarge : ∀ p ∈ P, B ^ 2 ≤ p)
    (hfpos : ∀ p ∈ P, 0 < f p)
    (hfsize : ∀ p ∈ P, f p ≤ 2 * p ^ e)
    (hfQ : ∀ p ∈ P, (f p).primeFactors ⊆ Q ∪ R)
    (hfR : ∀ p ∈ P, ∀ q ∈ R, (f p).factorization q ≤ 1) :
    ∑ p ∈ P, (1 : ℝ) / p ≤
      (2 / B) * (2 : ℝ)^R.card * ∏ q ∈ Q, (1 + (3 * e : ℝ) / j q) := by
  classical
  let t : ℝ := -(1 : ℝ) / (2 * e)
  let cap (q : ℕ) := if q ∈ R then 1 else ∑ p ∈ P, (f p).factorization q
  have hcapR (q : ℕ) (hq : q ∈ R) : cap q = 1 := if_pos hq
  have hC (m : ℕ) (hm : m ∈ P.image f) : m ≠ 0 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact (hfpos p hp).ne'
  have hCS (m : ℕ) (hm : m ∈ P.image f) : m.primeFactors ⊆ Q ∪ R := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact hfQ p hp
  have hCC (m : ℕ) (hm : m ∈ P.image f) (q : ℕ) (_ : q ∈ Q ∪ R) :
      m.factorization q ≤ cap q := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    by_cases hq : q ∈ R
    · simpa only [cap, if_pos hq] using hfR p hp q hq
    · simp only [cap, if_neg hq]
      exact Finset.single_le_sum (f := fun p => (f p).factorization q)
        (fun _ _ => Nat.zero_le _) hp
  have hProd :
      ∏ q ∈ Q ∪ R, ∑ i ∈ Finset.range (cap q + 1), ((q : ℝ) ^ t) ^ i ≤
        (2 : ℝ)^R.card * ∏ q ∈ Q, (1 + (3 * e : ℝ) / j q) := by
    rw [Finset.prod_union hQR, mul_comm]
    apply mul_le_mul
    · rw [← Finset.prod_const]
      apply Finset.prod_le_prod (by intros; positivity)
      intro q hq
      rw [hcapR q hq]
      simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
        pow_one]
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by have := hR q hq; omega)
      have ht0 : t ≤ 0 := by
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      have := Real.rpow_le_one_of_one_le_of_nonpos hq1 ht0
      linarith
    · apply Finset.prod_le_prod (by intros; positivity)
      intro q hq
      exact classWeightGeomBound q e (hQ q hq).1 he (j q) (hQ q hq).2.1
        (hQ q hq).2.2 (cap q)
    · positivity
    · positivity
  calc
    _ ≤ ∑ p ∈ P, (2 / B) * (f p : ℝ)^t := Finset.sum_le_sum
      (fun p hp => classTermBound p (f p) e B hB (hlarge p hp) (hfpos p hp) (hfsize p hp) he)
    _ = (2 / B) * ∑ m ∈ P.image f, (m : ℝ)^t := by
      rw [Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (2 / B) * ((2 : ℝ)^R.card * ∏ q ∈ Q, (1 + (3 * e : ℝ) / j q)) :=
      mul_le_mul_of_nonneg_left ((smoothPowSum_le_box (P.image f) (Q ∪ R) cap t hC hCS hCC).trans
        hProd) (by positivity)
    _ = _ := by ring
theorem nonnegSum_le_sum_of_cover {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (R : Finset β) (classes : β → Finset α) (w : α → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hcover : ∀ a ∈ s, ∃ r ∈ R, a ∈ classes r) :
    ∑ a ∈ s, w a ≤ ∑ r ∈ R, ∑ a ∈ classes r, w a := by
  classical
  have hsub : s ⊆ R.biUnion classes := by
    intro a ha
    exact Finset.mem_biUnion.mpr (hcover a ha)
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => hw a)).trans
  clear hcover hsub
  induction R using Finset.induction_on with
  | empty => simp
  | insert r R hr ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hr]
    have h := Finset.sum_union_inter (s₁ := classes r) (s₂ := R.biUnion classes) (f := w)
    have hnonneg : 0 ≤ ∑ a ∈ classes r ∩ R.biUnion classes, w a :=
      Finset.sum_nonneg fun a _ => hw a
    linarith

theorem tail_one_sub_sum_le_prod_one_sub {α : Type*} (P : Finset α) (f : α → ℝ)
    (h : ∀ a ∈ P, 0 ≤ f a ∧ f a ≤ 1) :
    1 - ∑ a ∈ P, f a ≤ ∏ a ∈ P, (1 - f a) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hP (b : α) (hb : b ∈ P) := h b (Finset.mem_insert_of_mem hb)
    obtain ⟨ha0, ha1⟩ := h a (Finset.mem_insert_self _ _)
    have hs : 0 ≤ ∑ b ∈ P, f b := Finset.sum_nonneg fun b hb => (hP b hb).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hmul := mul_le_mul_of_nonneg_left (ih hP) (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hs]

theorem invProdOneSub_le_inv_one_sub_bound {α : Type*} (P : Finset α) (f : α → ℝ) (T : ℝ)
    (ht : T < 1) (hs : ∑ a ∈ P, f a ≤ T) (h : ∀ a ∈ P, 0 ≤ f a ∧ f a ≤ 1) :
    ∏ a ∈ P, (1 - f a)⁻¹ ≤ (1 - T)⁻¹ := by
  rw [Finset.prod_inv_distrib]
  have hpos : 0 < 1 - T := sub_pos.mpr ht
  have hprod := tail_one_sub_sum_le_prod_one_sub P f h
  apply inv_anti₀ hpos
  linarith
def orderClasses (c : ℕ) : Finset ℕ :=
  (if 2 ∈ c.primeFactors then {2} else ∅) ∪
    c.primeFactors.biUnion (fun q => (q - 1).primeFactors.erase 2)

def classPrimes (c r : ℕ) : Finset ℕ :=
  if r = 2 then c.primeFactors else c.primeFactors.filter (fun q => q % r = 1)

def optionalPrime (c r : ℕ) : Finset ℕ :=
  if r ≠ 2 ∧ r ∈ c.primeFactors then {r} else ∅

theorem classPrimes_subset (c r : ℕ) : classPrimes c r ⊆ c.primeFactors := by
  unfold classPrimes
  split
  · exact Finset.Subset.rfl
  · exact Finset.filter_subset _ _

theorem optionalPrime_subset (c r : ℕ) : optionalPrime c r ⊆ c.primeFactors := by
  unfold optionalPrime
  split
  · simpa using ‹r ≠ 2 ∧ r ∈ c.primeFactors›.2
  · simp

theorem classPrimes_disjoint_optional (c r : ℕ) :
    Disjoint (classPrimes c r) (optionalPrime c r) := by
  by_cases h : r ≠ 2 ∧ r ∈ c.primeFactors
  · rw [optionalPrime, if_pos h, classPrimes, if_neg h.1]
    simp
  · rw [optionalPrime, if_neg h]
    exact Finset.disjoint_empty_right _

theorem prime_of_mem_orderClasses {c r : ℕ} (h : r ∈ orderClasses c) : r.Prime := by
  unfold orderClasses at h
  rcases Finset.mem_union.mp h with h | h
  · split at h
    · rw [Finset.mem_singleton] at h
      simpa [h] using Nat.prime_two
    · simp at h
  · obtain ⟨q, _, hq⟩ := Finset.mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors ((Finset.mem_erase.mp hq).2)

private theorem modEqOne_of_dvd_sub_one {q r : ℕ} (hq : 0 < q) (hr : 1 < r)
    (h : r ∣ q - 1) : q % r = 1 := by
  have hm := Nat.dvd_iff_mod_eq_zero.mp h
  have hq' : q = (q - 1) + 1 := by omega
  nth_rw 1 [hq']
  rw [Nat.add_mod, hm, Nat.mod_eq_of_lt hr, zero_add, Nat.mod_eq_of_lt hr]

theorem tail_geom_pos {p r : ℕ} (hr : 0 < r) : 0 < geom p r := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hr)
  have h': 1 ≤ geom p r := by simpa [geom] using h
  omega

/-- A prime above 2 occurring in an integer whose divisor sum is a power of c
has a witness among the canonical geometric-sum classes. -/
theorem admissiblePrimeClass {n p c b : ℕ} (hn : 0 < n) (hc : 2 ≤ c) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpn : p ∣ n) (hpow : ArithmeticFunction.sigma 1 n = c ^ b) :
    ∃ r ∈ orderClasses c, (geom p r).primeFactors ⊆ classPrimes c r ∪ optionalPrime c r ∧
      ∀ q ∈ optionalPrime c r, (geom p r).factorization q ≤ 1 := by
  have hc0 : c ≠ 0 := by omega
  obtain ⟨r, hr, _, hS, hcase⟩ := smooth_sigma_prime hn hc hp hpn hpow
  have rmem : r ∈ orderClasses c := by
    unfold orderClasses
    by_cases hr2 : r = 2
    · subst r
      have h2 : 2 ∣ geom p 2 := by
        obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
        rw [geom_two, hk]
        exact ⟨k + 1, by omega⟩
      have h2' : 2 ∈ c.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hS 2 Nat.prime_two h2, hc0⟩
      exact Finset.mem_union_left _ (by simp [h2'])
    · obtain ⟨q, hq, hqc, hrq⟩ := hcase.resolve_left hr2
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,
        Nat.mem_primeFactors.mpr ⟨hq, hqc, hc0⟩, ?_⟩)
      exact Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr
        ⟨hr, hrq, by have := hq.two_le; omega⟩⟩
  refine ⟨r, rmem, ?_, ?_⟩
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqm : q ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hS q hqp hqd, hc0⟩
    by_cases hr2 : r = 2
    · exact Finset.mem_union_left _ (by simp [classPrimes, hr2, hqm])
    · by_cases hqr : q = r
      · subst q
        exact Finset.mem_union_right _ (by simp [optionalPrime, hr2, hqm])
      · have hd := geom_prime_dvd_sub_one hr hqp hqr hqd
        have hm := modEqOne_of_dvd_sub_one hqp.pos hr.one_lt hd
        exact Finset.mem_union_left _ (by simp [classPrimes, hr2, hqm, hm])
  · intro q hq
    unfold optionalPrime at hq
    split at hq
    next hrR =>
      have hqr : q = r := Finset.mem_singleton.mp hq
      subst q
      by_contra hle
      have hnz := (tail_geom_pos hr.pos (p := p)).ne'
      have hd : r ^ 2 ∣ geom p r := (hr.pow_dvd_iff_le_factorization hnz).mpr (by omega)
      exact geom_prime_sq_not_dvd hr (hr.odd_of_ne_two hrR.1)
        ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hd) hd
    next => simp at hq

def classTailBound (c r : ℕ) : ℚ :=
  (if r ≠ 2 ∧ r ∈ c.primeFactors then 2 else 1) *
    ∏ q ∈ classPrimes c r, (1 + 3 * ((r - 1 : ℕ) : ℚ) / (Nat.log 2 q : ℚ))

def tailConst (c : ℕ) : ℚ := 2 * ∑ r ∈ orderClasses c, classTailBound c r

theorem cast_classTailBound (c r : ℕ) :
    (classTailBound c r : ℝ) = (2 : ℝ)^(optionalPrime c r).card *
      ∏ q ∈ classPrimes c r, (1 + (3 * ((r - 1 : ℕ) : ℝ)) / (Nat.log 2 q : ℝ)) := by
  unfold classTailBound optionalPrime
  split <;> push_cast <;> simp

theorem sumClassTails {n c b : ℕ} (P : Finset ℕ) (B : ℝ) (hB : 0 < B)
    (hn : 0 < n) (hc : 2 ≤ c) (hpow : ArithmeticFunction.sigma 1 n = c ^ b)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ B ^ 2 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ (tailConst c : ℝ) / B := by
  classical
  let classes (r : ℕ) := P.filter (fun p =>
    (geom p r).primeFactors ⊆ classPrimes c r ∪ optionalPrime c r ∧
      ∀ q ∈ optionalPrime c r, (geom p r).factorization q ≤ 1)
  have hcv (p : ℕ) (hp : p ∈ P) : ∃ r ∈ orderClasses c, p ∈ classes r := by
    obtain ⟨hpp, hp2, hpn, _⟩ := hP p hp
    obtain ⟨r, hr, hrs⟩ := admissiblePrimeClass hn hc hpp hp2 hpn hpow
    exact ⟨r, hr, Finset.mem_filter.mpr ⟨hp, hrs⟩⟩
  apply (nonnegSum_le_sum_of_cover P (orderClasses c) classes _ (fun _ => by positivity) hcv).trans
  have htotal : ((tailConst c : ℚ) : ℝ) / B =
      ∑ r ∈ orderClasses c, (2 / B) * (classTailBound c r : ℝ) := by
    unfold tailConst
    push_cast
    rw [← Finset.mul_sum]
    ring
  rw [htotal]
  apply Finset.sum_le_sum
  intro r hr
  have hrp := prime_of_mem_orderClasses hr
  have hre : 0 < r - 1 := by have := hrp.two_le; omega
  have hmem {p : ℕ} (hp : p ∈ classes r) := Finset.mem_filter.mp hp
  rw [cast_classTailBound, ← mul_assoc]
  apply singleClassTail (classes r) (classPrimes c r) (optionalPrime c r) (fun p => geom p r)
    (r - 1) B (Nat.log 2) hB hre (classPrimes_disjoint_optional c r)
  · intro q hq
    have hp := Nat.prime_of_mem_primeFactors (classPrimes_subset c r hq)
    exact ⟨hp.two_le, Nat.log_pos (by decide) hp.two_le, Nat.pow_log_le_self _ hp.ne_zero⟩
  · intro q hq
    exact (Nat.prime_of_mem_primeFactors (optionalPrime_subset c r hq)).two_le
  · exact (geom_strictMono hrp.one_lt).injective.injOn
  · exact fun p hp => (hP p (hmem hp).1).2.2.2
  · exact fun p _ => tail_geom_pos hrp.pos
  · intro p hp
    have hg := geom_succ_lt_two_mul_pow (hP p (hmem hp).1).1.one_lt (r - 1)
    rw [Nat.sub_add_cancel hrp.pos] at hg
    exact hg.le
  · exact fun p hp => (hmem hp).2.1
  · exact fun p hp => (hmem hp).2.2
end A234519

open scoped BigOperators
open Finset Nat
namespace A234519

theorem classTailBound_two_le {c : ℕ} (hc : 0 < c) :
    (classTailBound c 2 : ℝ) ≤ (8/3 : ℝ) * c := by
  rw [cast_classTailBound]
  simpa [optionalPrime, classPrimes] using evenClassProduct_le_base hc

theorem classTailBound_odd_le {c r : ℕ} (hc : 0 < c) (hr : r.Prime) (hr3 : 3 ≤ r) :
    (classTailBound c r : ℝ) ≤ (2 : ℝ) * c := by
  have hr2 : r ≠ 2 := by omega
  have hdiv (q : ℕ) (hq : q ∈ classPrimes c r) : r ∣ q - 1 := by
    have hmod : q % r = 1 := by
      simpa [classPrimes, hr2] using (Finset.mem_filter.mp (by simpa [classPrimes, hr2] using hq :
        q ∈ c.primeFactors.filter (fun q => q % r = 1))).2
    exact ⟨q / r, by have := Nat.mod_add_div q r; omega⟩
  have hprod := oddPrimeClassProduct_le_base hc hr hr3 (classPrimes c r) (classPrimes_subset c r) hdiv
  have hopt : (optionalPrime c r).card ≤ 1 := by
    unfold optionalPrime
    split <;> simp
  have hpopt : (2 : ℝ) ^ (optionalPrime c r).card ≤ 2 := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hopt
  rw [cast_classTailBound, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  refine mul_le_mul hpopt hprod ?_ (by norm_num)
  apply Finset.prod_nonneg
  intro q hq
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  positivity

theorem highTailConst_bound {c : ℕ} (hc : 0 < c) :
    (tailConst c : ℝ) / (c : ℝ) ^ 2 ≤
      (2 / (c : ℝ)) * (8/3 + 2 * ((Nat.log 2 c : ℕ) + 1 : ℝ)) := by
  classical
  let R := c.primeFactors.biUnion (fun q => (q - 1).primeFactors.erase 2)
  let W (r : ℕ) := (classTailBound c r : ℝ)
  let E := if 2 ∈ c.primeFactors then W 2 else 0
  have hR : R ⊆ c.primeFactors.biUnion (fun q => (q - 1).primeFactors) := by
    intro r hr
    obtain ⟨q, hq, hqr⟩ := Finset.mem_biUnion.mp hr
    exact Finset.mem_biUnion.mpr ⟨q, hq, (Finset.mem_erase.mp hqr).2⟩
  have hE : E ≤ (8/3 : ℝ) * c := by
    dsimp [E]
    split
    · exact classTailBound_two_le hc
    · positivity
  have hW (r : ℕ) (hr : r ∈ R) : W r ≤ 2 * (c : ℝ) := by
    obtain ⟨q, _, hqr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hqr
    have hprime := Nat.prime_of_mem_primeFactors hm
    exact classTailBound_odd_le hc hprime (by have := hprime.two_le; omega)
  have heq : ∑ r ∈ orderClasses c, W r = E + ∑ r ∈ R, W r := by
    have hdis : Disjoint ({2} : Finset ℕ) R := by
      rw [Finset.disjoint_singleton_left]
      simp [R, Finset.mem_biUnion]
    change ∑ r ∈ (if 2 ∈ c.primeFactors then {2} else ∅) ∪ R, W r = _
    by_cases h : 2 ∈ c.primeFactors
    · rw [if_pos h, Finset.sum_union hdis, Finset.sum_singleton]
      simp [E, h]
    · simp [E, h]
  refine highClassTailBound hc R hR W hE hW ?_
  unfold tailConst
  push_cast
  change 2 * (∑ r ∈ orderClasses c, W r) / (c : ℝ)^2 ≤ _
  rw [heq, div_mul_eq_mul_div]

end A234519

open scoped BigOperators
namespace A234519

theorem divisor_prime_tail {d b c B : ℕ} (hd : 0 < d) (hb : 0 < b) (hc : 2 ≤ c) (hB : 2 ≤ B)
    (hpow : sigma (d * b) = c ^ b) :
    (∑ p ∈ b.primeFactors.filter (fun p => ¬ p ≤ B ^ 2), (p : ℝ)⁻¹) ≤
      (tailConst c : ℝ) / (B : ℝ) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hpow' : ArithmeticFunction.sigma 1 (d * b) = c ^ b := by
    simpa [sigma, ArithmeticFunction.sigma_one_apply] using hpow
  have hp2 : 2 ≤ B ^ 2 := (by decide : (2 : ℕ) ≤ 2 ^ 2).trans (Nat.pow_le_pow_left hB _)
  have hsum := sumClassTails (b.primeFactors.filter (fun p => ¬p ≤ B ^ 2))
    (B : ℝ) hB0 (Nat.mul_pos hd hb) hc hpow' (by
      intro p hp
      obtain ⟨hp', hpl⟩ := Finset.mem_filter.mp hp
      have hB2 : B ^ 2 ≤ p := by omega
      exact ⟨Nat.prime_of_mem_primeFactors hp', by omega,
        dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp') d, by exact_mod_cast hB2⟩)
  simpa only [one_div] using hsum

theorem large_base_abundancy {d b c : ℕ} (hd : 0 < d) (hb : 2 ≤ b) (hc : 1024 ≤ c)
    (hpow : sigma (d * b) = c ^ b) : 3 * sigma b < 2 * c * b := by
  let B := c ^ 2
  have hB : 2 ≤ B := (by decide : (2 : ℕ) ≤ 1024 ^ 2).trans (Nat.pow_le_pow_left hc _)
  have hB2 : B ^ 2 = c ^ 4 := by dsimp [B]; rw [← pow_mul]
  have hsum := divisor_prime_tail hd (by omega : 0 < b) (by omega : 2 ≤ c) hB hpow
  rw [hB2, show (B : ℝ) = (c : ℝ) ^ 2 by simp [B]] at hsum
  have h := highBaseCutoff hc (highTailConst_bound (by omega : 0 < c)) (I := (sigma b : ℝ) / b)
    (fun hT => (all_prime_head_tail_bound (by omega : 1 < b) hT hsum).le)
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hh := (div_lt_iff₀ hb').mp h
  have : (3 : ℝ) * (sigma b : ℝ) < 2 * (c : ℝ) * (b : ℝ) := by linarith
  exact_mod_cast this

end A234519

namespace A234519SmallCertificate

abbrev Fraction := Nat × Nat

def addFrac : Fraction → Fraction → Fraction
  | (a,b), (c,d) => (a*d+b*c,b*d)

def mulFrac : Fraction → Fraction → Fraction
  | (a,b), (c,d) => (a*c,b*d)

def factorPrimes (n : Nat) : List Nat := n.primeFactorsList.eraseDups

def orders (support : List Nat) : List Nat :=
  ((if support.contains 2 then [2] else []) ++
    (support.flatMap fun q => (factorPrimes (q-1)).filter (· > 2))).eraseDups

def classSupport (support : List Nat) (r : Nat) : List Nat :=
  if r = 2 then support else support.filter (fun q => q % r = 1)

def classTail (support : List Nat) (r : Nat) : Fraction :=
  (classSupport support r).foldl (fun value q =>
    let j := Nat.log 2 q
    mulFrac value (j + 3 * (r-1), j))
    (if r ≠ 2 && support.contains r then (4,1) else (2,1))

def tailNumerator (support : List Nat) : Fraction :=
  (orders support).foldl (fun value r => addFrac value (classTail support r)) (0,1)

def coarseCheck (c : Nat) (total : Fraction) (k : Nat) : Bool :=
  let (num, den) := total
  let d := den * 10^k
  num < d && 3 * (3+56*k) * d ≤ 2*c*(d-num)

def coarse (c : Nat) : Bool :=
  let total := tailNumerator (factorPrimes c)
  (List.range' 1 6).any (coarseCheck c total)

def ceilingScale : Nat := 1000000000

def smoothNumbers (limit : Nat) : List Nat → List Nat
  | [] => [1]
  | q :: qs =>
    (List.range (Nat.log q limit + 1)).flatMap fun e =>
      let power := q ^ e
      (smoothNumbers (limit / power) qs).map (power * ·)

def repunit (p r : Nat) : Nat := (p^r-1)/(p-1)

def recoverRepunitBase (bound r value : Nat) : Nat :=
  let rec search (fuel low high : Nat) : Nat :=
    match fuel with
    | 0 => 0
    | fuel+1 =>
      if high < low then 0 else
        let mid := (low+high)/2
        let guess := repunit mid r
        if guess = value then mid
        else if guess > value then search fuel low (mid-1)
        else search fuel (mid+1) high
  if r = 2 then value - 1 else search (Nat.log 2 bound + 2) 2 bound

def ceilingAbundancy (value p : Nat) : Nat := (value*p+p-2)/(p-1)

def oddPrime (p : Nat) : Bool := p ≥ 3 && p % 2 = 1 && p.minFac = p

def potentialHead (support : List Nat) (bound : Nat) : List Nat :=
  ((orders support).flatMap fun r =>
    let limit := repunit bound r
    let Q := classSupport support r
    let vals := smoothNumbers limit Q
    let vals := if r ≠ 2 && support.contains r then
      vals ++ (smoothNumbers (limit / r) Q).map (r * ·) else vals
    vals.map (recoverRepunitBase bound r)).eraseDups.filter oddPrime

def fineCheck (c B : Nat) : Bool :=
  let support := factorPrimes c
  let (num,den) := tailNumerator support
  let d := den*B
  let base := if c = 6 then 3*ceilingScale/2 else 2*ceilingScale
  let value := (potentialHead support (B*B)).foldl ceilingAbundancy base
  num < d &&
    (if c=6 then value*d < 5*(d-num)*ceilingScale else
      3*value*d ≤ 2*c*(d-num)*ceilingScale)

def fineWitness (c : Nat) : Nat :=
  if c ∈ [3, 5, 9, 13, 15, 17, 19, 25, 27, 32, 35, 37, 41, 45, 49, 51, 64, 65, 73, 75, 81, 85, 95, 97, 101, 109, 111, 113, 119, 123, 128, 151, 169, 175, 181] then 10 else
  if c ∈ [7, 16, 21, 29, 31, 33, 34, 39, 43, 53, 57, 61, 63, 67, 68, 69, 71, 74, 79, 87, 89, 93, 99, 105, 115, 117, 121, 127, 129, 131, 136, 137, 143, 145, 146, 147, 148, 152, 157, 159, 171, 183, 187, 189, 194, 195, 199, 202, 207] then 20 else
  if c ∈ [8, 10, 11, 20, 22, 23, 26, 28, 36, 38, 40, 44, 46, 47, 48, 50, 52, 54, 55, 56, 58, 59, 62, 72, 76, 77, 80, 82, 83, 86, 88, 91, 92, 94, 96, 98, 100, 103, 104, 106, 108, 112, 116, 122, 124, 130, 133, 134, 139, 141, 142, 144, 149, 155, 158, 160, 161, 162, 164, 165, 170, 172, 173, 176, 177, 178, 184, 188, 190, 191, 192, 196, 200, 201, 203, 206, 208, 212, 216, 217, 223, 224, 231, 233, 235, 238, 249, 253, 260] then 50 else
  if c ∈ [14, 18, 24, 60, 66, 70, 78, 90, 102, 107, 110, 114, 118, 120, 132, 138, 140, 150, 154, 156, 166, 167, 174, 179, 180, 182, 186, 198, 204, 214, 220, 222, 228, 230, 234, 236, 240, 246, 258, 264, 266, 269, 270, 276] then 100 else
  if c ∈ [12, 30, 42, 84, 126, 168, 227, 252, 263] then 200 else
  if c = 210 then 250 else
  if c ∈ [6] then 500 else
  0

def checkSmall (c : Nat) : Bool := c = 4 || coarse c || fineCheck c (fineWitness c)

def certificateChunk (k : Nat) : Bool :=
  (List.range' (3+16*k) 16).all checkSmall

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : certificateChunk 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : certificateChunk 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : certificateChunk 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : certificateChunk 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : certificateChunk 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece83 : (List.range' 83 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece84 : (List.range' 84 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece85 : (List.range' 85 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece86 : (List.range' 86 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece87 : (List.range' 87 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece91 : (List.range' 91 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece95 : (List.range' 95 4).all checkSmall = true := by decide +kernel
private theorem chunk5 : certificateChunk 5 = true := by
  change ((List.range' 83 1 ++ List.range' 84 1 ++ List.range' 85 1 ++ List.range' 86 1 ++ List.range' 87 4 ++ List.range' 91 4 ++ List.range' 95 4).all checkSmall) = true
  simp only [List.all_append, piece83, piece84, piece85, piece86, piece87, piece91, piece95, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : certificateChunk 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece115 : (List.range' 115 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece119 : (List.range' 119 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece123 : (List.range' 123 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece124 : (List.range' 124 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece125 : (List.range' 125 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece126 : (List.range' 126 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece127 : (List.range' 127 4).all checkSmall = true := by decide +kernel
private theorem chunk7 : certificateChunk 7 = true := by
  change ((List.range' 115 4 ++ List.range' 119 4 ++ List.range' 123 1 ++ List.range' 124 1 ++ List.range' 125 1 ++ List.range' 126 1 ++ List.range' 127 4).all checkSmall) = true
  simp only [List.all_append, piece115, piece119, piece123, piece124, piece125, piece126, piece127, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk8 : certificateChunk 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk9 : certificateChunk 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece163 : (List.range' 163 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece167 : (List.range' 167 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece168 : (List.range' 168 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece169 : (List.range' 169 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece170 : (List.range' 170 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece171 : (List.range' 171 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece175 : (List.range' 175 4).all checkSmall = true := by decide +kernel
private theorem chunk10 : certificateChunk 10 = true := by
  change ((List.range' 163 4 ++ List.range' 167 1 ++ List.range' 168 1 ++ List.range' 169 1 ++ List.range' 170 1 ++ List.range' 171 4 ++ List.range' 175 4).all checkSmall) = true
  simp only [List.all_append, piece163, piece167, piece168, piece169, piece170, piece171, piece175, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece179 : (List.range' 179 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece183 : (List.range' 183 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece187 : (List.range' 187 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece191 : (List.range' 191 4).all checkSmall = true := by decide +kernel
private theorem chunk11 : certificateChunk 11 = true := by
  change ((List.range' 179 4 ++ List.range' 183 4 ++ List.range' 187 4 ++ List.range' 191 4).all checkSmall) = true
  simp only [List.all_append, piece179, piece183, piece187, piece191, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece195 : (List.range' 195 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece199 : (List.range' 199 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece203 : (List.range' 203 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece207 : (List.range' 207 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece208 : (List.range' 208 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece209 : (List.range' 209 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem only210 : checkSmall 210 = true := by decide +kernel
private theorem piece210 : (List.range' 210 1).all checkSmall = true := by simpa using only210
private theorem chunk12 : certificateChunk 12 = true := by
  change ((List.range' 195 4 ++ List.range' 199 4 ++ List.range' 203 4 ++ List.range' 207 1 ++ List.range' 208 1 ++ List.range' 209 1 ++ List.range' 210 1).all checkSmall) = true
  simp only [List.all_append, piece195, piece199, piece203, piece207, piece208, piece209, piece210, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk13 : certificateChunk 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece227 : (List.range' 227 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece228 : (List.range' 228 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece229 : (List.range' 229 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece230 : (List.range' 230 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece231 : (List.range' 231 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece235 : (List.range' 235 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece239 : (List.range' 239 4).all checkSmall = true := by decide +kernel
private theorem chunk14 : certificateChunk 14 = true := by
  change ((List.range' 227 1 ++ List.range' 228 1 ++ List.range' 229 1 ++ List.range' 230 1 ++ List.range' 231 4 ++ List.range' 235 4 ++ List.range' 239 4).all checkSmall) = true
  simp only [List.all_append, piece227, piece228, piece229, piece230, piece231, piece235, piece239, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece243 : (List.range' 243 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece247 : (List.range' 247 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece251 : (List.range' 251 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece252 : (List.range' 252 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece253 : (List.range' 253 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece254 : (List.range' 254 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece255 : (List.range' 255 4).all checkSmall = true := by decide +kernel
private theorem chunk15 : certificateChunk 15 = true := by
  change ((List.range' 243 4 ++ List.range' 247 4 ++ List.range' 251 1 ++ List.range' 252 1 ++ List.range' 253 1 ++ List.range' 254 1 ++ List.range' 255 4).all checkSmall) = true
  simp only [List.all_append, piece243, piece247, piece251, piece252, piece253, piece254, piece255, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece259 : (List.range' 259 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece263 : (List.range' 263 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece264 : (List.range' 264 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece265 : (List.range' 265 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece266 : (List.range' 266 1).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece267 : (List.range' 267 4).all checkSmall = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem piece271 : (List.range' 271 4).all checkSmall = true := by decide +kernel
private theorem chunk16 : certificateChunk 16 = true := by
  change ((List.range' 259 4 ++ List.range' 263 1 ++ List.range' 264 1 ++ List.range' 265 1 ++ List.range' 266 1 ++ List.range' 267 4 ++ List.range' 271 4).all checkSmall) = true
  simp only [List.all_append, piece259, piece263, piece264, piece265, piece266, piece267, piece271, Bool.and_true]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk17 : certificateChunk 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk18 : certificateChunk 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk19 : certificateChunk 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk20 : certificateChunk 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk21 : certificateChunk 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk22 : certificateChunk 22 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk23 : certificateChunk 23 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk24 : certificateChunk 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk25 : certificateChunk 25 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk26 : certificateChunk 26 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk27 : certificateChunk 27 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk28 : certificateChunk 28 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk29 : certificateChunk 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk30 : certificateChunk 30 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk31 : certificateChunk 31 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk32 : certificateChunk 32 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk33 : certificateChunk 33 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk34 : certificateChunk 34 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk35 : certificateChunk 35 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk36 : certificateChunk 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk37 : certificateChunk 37 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk38 : certificateChunk 38 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk39 : certificateChunk 39 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk40 : certificateChunk 40 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk41 : certificateChunk 41 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk42 : certificateChunk 42 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk43 : certificateChunk 43 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk44 : certificateChunk 44 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk45 : certificateChunk 45 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk46 : certificateChunk 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk47 : certificateChunk 47 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk48 : certificateChunk 48 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk49 : certificateChunk 49 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk50 : certificateChunk 50 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk51 : certificateChunk 51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk52 : certificateChunk 52 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk53 : certificateChunk 53 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk54 : certificateChunk 54 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk55 : certificateChunk 55 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk56 : certificateChunk 56 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk57 : certificateChunk 57 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk58 : certificateChunk 58 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk59 : certificateChunk 59 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk60 : certificateChunk 60 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk61 : certificateChunk 61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk62 : certificateChunk 62 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chunk63 : certificateChunk 63 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_checks (c : Nat) (hl : 3 ≤ c) (hu : c < 1024) : checkSmall c = true := by
  let k := (c-3)/16
  have hk : k < 64 := by dsimp [k]; omega
  have hChunk : certificateChunk k = true := by
    interval_cases k
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
    · exact chunk8
    · exact chunk9
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
    · exact chunk16
    · exact chunk17
    · exact chunk18
    · exact chunk19
    · exact chunk20
    · exact chunk21
    · exact chunk22
    · exact chunk23
    · exact chunk24
    · exact chunk25
    · exact chunk26
    · exact chunk27
    · exact chunk28
    · exact chunk29
    · exact chunk30
    · exact chunk31
    · exact chunk32
    · exact chunk33
    · exact chunk34
    · exact chunk35
    · exact chunk36
    · exact chunk37
    · exact chunk38
    · exact chunk39
    · exact chunk40
    · exact chunk41
    · exact chunk42
    · exact chunk43
    · exact chunk44
    · exact chunk45
    · exact chunk46
    · exact chunk47
    · exact chunk48
    · exact chunk49
    · exact chunk50
    · exact chunk51
    · exact chunk52
    · exact chunk53
    · exact chunk54
    · exact chunk55
    · exact chunk56
    · exact chunk57
    · exact chunk58
    · exact chunk59
    · exact chunk60
    · exact chunk61
    · exact chunk62
    · exact chunk63
  have hc : c ∈ List.range' (3+16*k) 16 := by
    rw [List.mem_range']
    refine ⟨(c-3)%16, Nat.mod_lt _ (by decide), ?_⟩
    dsimp [k]
    omega
  exact List.all_eq_true.mp hChunk c hc

end A234519SmallCertificate

namespace A234519SmallCertificate

def binarySearch (f : Nat → Nat) (value : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, low, high =>
    if high < low then 0 else
      let mid := (low+high)/2
      let guess := f mid
      if guess = value then mid
      else if guess > value then binarySearch f value fuel low (mid-1)
      else binarySearch f value fuel (mid+1) high

theorem binarySearch_correct (f : Nat → Nat) (hmono : StrictMono f)
    (fuel low high p : Nat) (hl : low ≤ p) (hu : p ≤ high)
    (hsize : high+1-low < 2^fuel) :
    binarySearch f (f p) fuel low high = p := by
  induction fuel generalizing low high with
  | zero =>
    simp at hsize
    omega
  | succ k ih =>
    rw [pow_succ] at hsize
    have hc : ¬high < low := by omega
    let mid := (low+high)/2
    change binarySearch f (f p) (k+1) low high = p
    rw [binarySearch, if_neg hc]
    change (if f mid = f p then mid else if f mid > f p then
      binarySearch f (f p) k low (mid-1) else binarySearch f (f p) k (mid+1) high) = p
    rcases lt_trichotomy p mid with hp | hp | hp
    · have hlt : f p < f mid := hmono hp
      rw [if_neg hlt.ne.symm, if_pos hlt]
      apply ih low (mid-1) hl (by omega)
      dsimp [mid]
      dsimp [mid] at hp
      omega
    · subst p
      simp
    · have hlt : f mid < f p := hmono hp
      rw [if_neg hlt.ne, if_neg (not_lt.mpr hlt.le)]
      apply ih (mid+1) high (by omega) hu
      dsimp [mid]
      omega


end A234519SmallCertificate

namespace A234519SmallCertificate

private theorem search_eq_geom (r value fuel low high : ℕ) (hl : 2 ≤ low) :
    recoverRepunitBase.search r value fuel low high =
      binarySearch (fun p => A234519.geom p r) value fuel low high := by
  induction fuel generalizing low high with
  | zero => rfl
  | succ k ih =>
    rw [recoverRepunitBase.search, binarySearch]
    by_cases h : high < low
    · simp [h]
    · simp only [if_neg h]
      let mid := (low + high) / 2
      have hm : 2 ≤ mid := by dsimp [mid]; omega
      change (if repunit mid r = value then mid else if repunit mid r > value then
        recoverRepunitBase.search r value k low (mid - 1) else
          recoverRepunitBase.search r value k (mid + 1) high) =
        (if A234519.geom mid r = value then mid else if A234519.geom mid r > value then
          binarySearch (fun p => A234519.geom p r) value k low (mid - 1) else
            binarySearch (fun p => A234519.geom p r) value k (mid + 1) high)
      have hr : repunit mid r = A234519.geom mid r :=
        (A234519.geom_eq_div_pow_sub (by omega) r).symm
      rw [hr, ih low (mid - 1) hl, ih (mid + 1) high (by omega)]

theorem recoverRepunitBase_correct {p r bound : ℕ} (hp : 2 ≤ p) (hpb : p ≤ bound) (hr : 1 < r) :
    recoverRepunitBase bound r (repunit p r) = p := by
  by_cases htwo : r = 2
  · subst r
    rw [recoverRepunitBase, if_pos rfl]
    have he : repunit p 2 = A234519.geom p 2 :=
      (A234519.geom_eq_div_pow_sub (by omega) 2).symm
    rw [he, A234519.geom_two]
    omega
  · rw [recoverRepunitBase, if_neg htwo, search_eq_geom _ _ _ _ _ (by decide : 2 ≤ 2)]
    have he : repunit p r = A234519.geom p r :=
      (A234519.geom_eq_div_pow_sub (by omega) r).symm
    rw [he]
    have hcut : bound < 2 ^ (Nat.log 2 bound).succ :=
      Nat.lt_pow_succ_log_self (by decide) bound
    have hg : (Nat.log 2 bound).succ ≤ Nat.log 2 bound + 2 := by omega
    have hcut' := hcut.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hg)
    exact binarySearch_correct (fun p => A234519.geom p r) (A234519.geom_strictMono hr)
      _ _ _ _ hp hpb (by omega)

end A234519SmallCertificate

open scoped BigOperators
namespace A234519SmallCertificate

theorem head_mem_factorPrimes_iff {p n : ℕ} (hn : n ≠ 0) :
    p ∈ factorPrimes n ↔ Nat.Prime p ∧ p ∣ n := by
  simpa [factorPrimes] using Nat.mem_primeFactorsList (n := n) (p := p) hn

theorem smoothNumbers_complete (qs : List ℕ) {value limit : ℕ}
    (hprime : ∀ q ∈ qs, Nat.Prime q) (hvalue : 0 < value) (hle : value ≤ limit)
    (hs : ∀ p : ℕ, Nat.Prime p → p ∣ value → p ∈ qs) :
    value ∈ smoothNumbers limit qs := by
  induction qs generalizing value limit with
  | nil =>
    have hv : value = 1 := by
      by_contra hv
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hv
      exact List.not_mem_nil (hs p hp hd)
    simp [smoothNumbers, hv]
  | cons q qs ih =>
    have hq := hprime q (by simp)
    let e := value.factorization q
    let w := value / q ^ e
    have hd := Nat.ordProj_dvd value q
    change q ^ e ∣ value at hd
    have hfactor := Nat.ordProj_mul_ordCompl_eq_self value q
    change q ^ e * w = value at hfactor
    have hwp := Nat.ordCompl_pos q hvalue.ne'
    change 0 < w at hwp
    have hwle : w ≤ limit / q ^ e := Nat.div_le_div_right hle
    have hwsp (p : ℕ) (hp : Nat.Prime p) (hpd : p ∣ w) : p ∈ qs := by
      have hwd := Nat.ordCompl_dvd value q
      change w ∣ value at hwd
      rcases List.mem_cons.mp (hs p hp (hpd.trans hwd)) with rfl | hm
      · exact (Nat.not_dvd_ordCompl hq hvalue.ne' hpd).elim
      · exact hm
    have hel : e ≤ Nat.log q limit :=
      (Nat.le_log_iff_pow_le hq.one_lt (hvalue.trans_le hle).ne').mpr
        ((Nat.le_of_dvd hvalue hd).trans hle)
    simp only [smoothNumbers, List.mem_flatMap]
    refine ⟨e, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨w, ?_, hfactor⟩⟩
    exact ih (fun p hp => hprime p (by simp [hp])) hwp hwle hwsp

theorem mem_orders_two {support : List ℕ} (h : 2 ∈ support) : 2 ∈ orders support := by
  simp [orders, h]

theorem mem_orders_odd {support : List ℕ} {q r : ℕ} (hq : q ∈ support) (hq' : Nat.Prime q)
    (hr : Nat.Prime r) (hrgt : 2 < r) (hdiv : r ∣ q - 1) : r ∈ orders support := by
  simp only [orders, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
  refine Or.inr ⟨q, hq, List.mem_filter.mpr ⟨?_, by simpa using hrgt⟩⟩
  apply (head_mem_factorPrimes_iff (show q - 1 ≠ 0 by have := hq'.two_le; omega)).mpr
  exact ⟨hr, hdiv⟩

theorem classSupport_prime {support : List ℕ} (hs : ∀ q ∈ support, Nat.Prime q) (r : ℕ) :
    ∀ q ∈ classSupport support r, Nat.Prime q := by
  intro q hq
  apply hs q
  unfold classSupport at hq
  split at hq
  · exact hq
  · exact (List.mem_filter.mp hq).1

theorem mem_classSupport_of_dvd {support : List ℕ} {q r : ℕ} (hq : q ∈ support)
    (hqp : Nat.Prime q) (hr : 1 < r) (hd : r ∣ q - 1) : q ∈ classSupport support r := by
  by_cases he : r = 2
  · simp [classSupport, he, hq]
  have hqmod : q % r = 1 := by
    have hqeq : (q - 1) + 1 = q := by have := hqp.two_le; omega
    rw [← hqeq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.mod_eq_of_lt hr, zero_add,
      Nat.mod_eq_of_lt hr]
  simp [classSupport, he, hq, hqmod]

theorem value_mem_class {support : List ℕ} {r value limit : ℕ} (hr : Nat.Prime r)
    (hs : ∀ q ∈ support, Nat.Prime q) (hv : 0 < value) (hle : value ≤ limit)
    (hall : ∀ q, Nat.Prime q → q ∣ value →
      q ∈ classSupport support r ∨ (q = r ∧ r ≠ 2 ∧ r ∈ support))
    (hsq : r ≠ 2 → ¬ r ^ 2 ∣ value) :
    value ∈ smoothNumbers limit (classSupport support r) ∨
      r ≠ 2 ∧ r ∈ support ∧
      value ∈ (smoothNumbers (limit / r) (classSupport support r)).map (r * ·) := by
  by_cases ho : r ≠ 2 ∧ r ∈ support ∧ r ∣ value
  · obtain ⟨hne, hrs, ⟨w, hw⟩⟩ := ho
    have hwp : 0 < w := by
      by_contra h
      have hw0 : w = 0 := by omega
      rw [hw, hw0, mul_zero] at hv
      omega
    have hwle : w ≤ limit / r := (Nat.le_div_iff_mul_le hr.pos).mpr (by simpa [hw, mul_comm] using hle)
    have hwq (q) (hq : Nat.Prime q) (hd : q ∣ w) : q ∈ classSupport support r := by
      have hd' : q ∣ value := hw ▸ dvd_mul_of_dvd_right hd r
      rcases hall q hq hd' with hm | ⟨rfl, _, _⟩
      · exact hm
      · exfalso
        apply hsq hne
        rw [hw, pow_two]
        exact Nat.mul_dvd_mul_left _ hd
    exact Or.inr ⟨hne, hrs, List.mem_map.mpr ⟨w,
      smoothNumbers_complete _ (classSupport_prime hs _) hwp hwle hwq, hw.symm⟩⟩
  · apply Or.inl
    apply smoothNumbers_complete _ (classSupport_prime hs _) hv hle
    intro q hq hd
    rcases hall q hq hd with hm | ⟨rfl, hne, hmem⟩
    · exact hm
    · exact (ho ⟨hne, hmem, hd⟩).elim

theorem mem_head_of_value {support : List ℕ} {bound p r : ℕ} (ho : r ∈ orders support)
    (hp : Nat.Prime p) (hpodd : p % 2 = 1)
    (hrec : recoverRepunitBase bound r (repunit p r) = p)
    (hv : repunit p r ∈ smoothNumbers (repunit bound r) (classSupport support r) ∨
      r ≠ 2 ∧ r ∈ support ∧
      repunit p r ∈ (smoothNumbers (repunit bound r / r) (classSupport support r)).map (r * ·)) :
    p ∈ potentialHead support bound := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hmin : p.minFac = p := hp.minFac_eq
  simp only [potentialHead, List.mem_filter, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · refine ⟨r, ho, List.mem_map.mpr ⟨repunit p r, ?_, hrec⟩⟩
    rcases hv with hf | ⟨hr, hrs, hg⟩
    · split
      · exact List.mem_append_left _ hf
      · exact hf
    · simp [hr, hrs, hg]
  · simp [oddPrime, hp3, hpodd, hmin]

theorem repunit_eq_geom {p : ℕ} (hp : 2 ≤ p) (r : ℕ) :
    repunit p r = A234519.geom p r := by
  exact (Nat.geomSum_eq hp r).symm

theorem prime_mem_potentialHead {n c b bound p : ℕ} (hn : 0 < n) (hc : 2 ≤ c)
    (hp : Nat.Prime p) (hpodd : p % 2 = 1) (hpn : p ∣ n) (hpbound : p ≤ bound)
    (hpow : ArithmeticFunction.sigma 1 n = c ^ b)
    (hrec : ∀ r, Nat.Prime r → recoverRepunitBase bound r (repunit p r) = p) :
    p ∈ potentialHead (factorPrimes c) bound := by
  obtain ⟨r, hr, _, hsupport, hcases⟩ := A234519.smooth_sigma_prime hn hc hp hpn hpow
  have hpos : 0 < A234519.geom p r := by
    have hz := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hr.pos : 0 ∈ Finset.range r)
    have h1 : 1 ≤ A234519.geom p r := by simpa [A234519.geom] using hz
    omega
  have ho : r ∈ orders (factorPrimes c) := by
    by_cases hr2 : r = 2
    · subst r
      have h2 : 2 ∣ A234519.geom p 2 := by
        simp [A234519.geom, Finset.sum_range_succ, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpodd]
      exact mem_orders_two ((head_mem_factorPrimes_iff (by omega)).mpr
        ⟨Nat.prime_two, hsupport 2 Nat.prime_two h2⟩)
    · obtain ⟨q, hq, hqc, hrq⟩ := hcases.resolve_left hr2
      exact mem_orders_odd ((head_mem_factorPrimes_iff (by omega)).mpr ⟨hq, hqc⟩)
        hq hr (by have := hr.two_le; omega) hrq
  apply mem_head_of_value ho hp hpodd (hrec r hr)
  have hpgeom := repunit_eq_geom hp.two_le r
  have hbgeom := repunit_eq_geom (hp.two_le.trans hpbound) r
  rw [hpgeom]
  apply value_mem_class hr (fun q hq => ((head_mem_factorPrimes_iff (by omega)).mp hq).1) hpos
  · rw [hbgeom]
    exact (A234519.geom_strictMono hr.one_lt).monotone hpbound
  · intro q hq hqd
    have hmem := (head_mem_factorPrimes_iff (by omega)).mpr ⟨hq, hsupport q hq hqd⟩
    by_cases hr2 : r = 2
    · exact Or.inl (by simp [classSupport, hr2, hmem])
    by_cases hqr : q = r
    · exact Or.inr ⟨hqr, hr2, hqr ▸ hmem⟩
    exact Or.inl (mem_classSupport_of_dvd hmem hq hr.one_lt
      (A234519.geom_prime_dvd_sub_one hr hq hqr hqd))
  · intro hne hrd
    exact A234519.geom_prime_sq_not_dvd hr (hr.odd_of_ne_two hne)
      ((dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hrd) hrd

theorem potentialHead_prime {support : List ℕ} {bound p : ℕ}
    (h : p ∈ potentialHead support bound) : Nat.Prime p := by
  have hf : oddPrime p = true := (List.mem_filter.mp h).2
  simp only [oddPrime, Bool.and_eq_true, decide_eq_true_eq] at hf
  exact Nat.prime_def_minFac.mpr ⟨by omega, hf.2⟩

theorem prod_toFinset_le_list_prod {α : Type*} [DecidableEq α] (xs : List α) (f : α → ℝ)
    (h : ∀ p ∈ xs, 1 ≤ f p) : (∏ p ∈ xs.toFinset, f p) ≤ (xs.map f).prod := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have hp : 1 ≤ f p := h p (by simp)
    have hxs (q) (hq : q ∈ xs) : 1 ≤ f q := h q (by simp [hq])
    rw [List.toFinset_cons, List.map_cons, List.prod_cons]
    by_cases H : p ∈ xs.toFinset
    · rw [Finset.insert_eq_of_mem H]
      calc
        _ = 1 * (∏ q ∈ xs.toFinset, f q) := by simp
        _ ≤ f p * (∏ q ∈ xs.toFinset, f q) := mul_le_mul_of_nonneg_right hp
          (Finset.prod_nonneg fun q hq => (hxs q (List.mem_toFinset.mp hq)).trans' zero_le_one)
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih hxs) (hp.trans' zero_le_one)
    · rw [Finset.prod_insert H]
      exact mul_le_mul_of_nonneg_left (ih hxs) (hp.trans' zero_le_one)

/-- Bound a finite product over actual primes by a list covering all odd primes.
The factor at 2 has its own bound. -/
theorem headProduct_le_list {small : Finset ℕ} {xs : List ℕ} {g f : ℕ → ℝ} {base : ℝ}
    (hmem : ∀ p ∈ small, p ≠ 2 → p ∈ xs) (hf : ∀ p ∈ xs, 1 ≤ f p)
    (hg : ∀ p ∈ small, 0 ≤ g p) (hle : ∀ p ∈ small, p ≠ 2 → g p ≤ f p)
    (hbase : 1 ≤ base) (h2 : 2 ∈ small → g 2 ≤ base) :
    (∏ p ∈ small, g p) ≤ base * (xs.map f).prod := by
  have hg0 : ∀ p ∈ small.erase 2, 0 ≤ g p := fun p hp => hg p (Finset.mem_erase.mp hp).2
  have hmem' : small.erase 2 ⊆ xs.toFinset := by
    intro p hp
    exact List.mem_toFinset.mpr (hmem p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
  have hp₁ : (∏ p ∈ small.erase 2, g p) ≤ ∏ p ∈ small.erase 2, f p := by
    apply Finset.prod_le_prod hg0
    intro p hp
    exact hle p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
  have hp₂ : (∏ p ∈ small.erase 2, f p) ≤ (xs.map f).prod := by
    apply le_trans _ (prod_toFinset_le_list_prod xs f hf)
    exact Finset.prod_le_prod_of_subset_of_one_le hmem'
      (fun p hp => (hf p (List.mem_toFinset.mp (hmem' hp))).trans' zero_le_one)
      (fun p hp _ => hf p (List.mem_toFinset.mp hp))
  have hg0prod := Finset.prod_nonneg hg0
  suffices hh : (∏ p ∈ small, g p) ≤ base * ∏ p ∈ small.erase 2, g p by
    exact hh.trans (mul_le_mul_of_nonneg_left (hp₁.trans hp₂) (hbase.trans' zero_le_one))
  by_cases H : 2 ∈ small
  · have hh : (∏ p ∈ small, g p) = g 2 * ∏ p ∈ small.erase 2, g p := by
      nth_rw 1 [← Finset.insert_erase H]
      rw [Finset.prod_insert (by simp : 2 ∉ small.erase 2)]
    rw [hh]
    exact mul_le_mul_of_nonneg_right (h2 H) hg0prod
  · calc
      _ = 1 * (∏ p ∈ small.erase 2, g p) := by simp [Finset.erase_eq_of_notMem H]
      _ ≤ _ := mul_le_mul_of_nonneg_right hbase hg0prod

end A234519SmallCertificate

namespace A234519SmallCertificate

theorem upper_from_guard {c head scale num den : Nat} (hs : 0 < scale)
    (ht : num < den) (hcomp : 3*head*den ≤ 2*c*scale*(den-num)) :
    ((head : ℝ)/scale)/(1-(num : ℝ)/den) ≤ (2*c : ℝ)/3 := by
  have hd : 0 < den := by omega
  have hNr : (num : ℝ) < den := by exact_mod_cast ht
  have hDr : 0 < (den : ℝ) := by exact_mod_cast hd
  have hSr : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hSub : 0 < (den : ℝ)-num := sub_pos.mpr hNr
  have hNat : ((den-num : Nat) : ℝ) = (den : ℝ)-num := Nat.cast_sub ht.le
  have hR : 3*(head : ℝ)*den ≤ 2*(c : ℝ)*scale*((den-num : Nat) : ℝ) := by
    exact_mod_cast hcomp
  rw [hNat] at hR
  calc
    ((head : ℝ)/scale)/(1-(num : ℝ)/den) =
        ((head : ℝ)*den)/(scale*((den : ℝ)-num)) := by
      have hh : 1 - (num : ℝ)/den ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt ((div_lt_one hDr).2 hNr))
      field_simp
    _ ≤ (2*c : ℝ)/3 := by
      apply (div_le_div_iff₀ (mul_pos hSr hSub) (by norm_num)).2
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hR

theorem upper_five_from_guard {head scale num den : Nat} (hs : 0 < scale)
    (ht : num < den) (hcomp : head*den < 5*scale*(den-num)) :
    ((head : ℝ)/scale)/(1-(num : ℝ)/den) < 5 := by
  have hd : 0 < den := by omega
  have hNr : (num : ℝ) < den := by exact_mod_cast ht
  have hDr : 0 < (den : ℝ) := by exact_mod_cast hd
  have hSr : 0 < (scale : ℝ) := by exact_mod_cast hs
  have hSub : 0 < (den : ℝ)-num := sub_pos.mpr hNr
  have hNat : ((den-num : Nat) : ℝ) = (den : ℝ)-num := Nat.cast_sub ht.le
  have hR : (head : ℝ)*den < 5*(scale : ℝ)*((den-num : Nat) : ℝ) := by
    exact_mod_cast hcomp
  rw [hNat] at hR
  calc
    ((head : ℝ)/scale)/(1-(num : ℝ)/den) =
        ((head : ℝ)*den)/(scale*((den : ℝ)-num)) := by
      have hh : 1-(num : ℝ)/den ≠ 0 :=
        sub_ne_zero.mpr (ne_of_gt ((div_lt_one hDr).2 hNr))
      field_simp
    _ < 5 := by
      apply (div_lt_iff₀ (mul_pos hSr hSub)).2
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hR

theorem certificate_log_ten : Real.log 10 ≤ 7/3 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).2
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (7/3 : ℝ)) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

theorem round_mul_spec (value p : Nat) (hp : 2 ≤ p) :
    (value : ℝ) * ((p : ℝ)/((p : ℝ)-1)) ≤
      (((value*p+p-2)/(p-1) : Nat) : ℝ) := by
  set d := p - 1
  set v := value * p
  have hd : 0 < d := by omega
  have he : value*p+p-2 = v+d-1 := by dsimp [v,d]; omega
  have hquot := Nat.mod_add_div (v+d-1) d
  have hmod := Nat.mod_lt (v+d-1) hd
  have hel : v ≤ ((v+d-1)/d)*d := by
    rw [Nat.mul_comm]
    omega
  have hcast : ((v : Nat) : ℝ) ≤ (((v+d-1)/d : Nat) : ℝ)*(d : ℝ) := by
    exact_mod_cast hel
  rw [he, ← mul_div_assoc]
  have hcastd : (d : ℝ) = (p : ℝ)-1 := by
    dsimp [d]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  rw [← hcastd]
  have hcastv : (v : ℝ) = (value : ℝ)*(p : ℝ) := by dsimp [v]; norm_cast
  rw [← hcastv]
  exact (div_le_iff₀ (by exact_mod_cast hd)).2 hcast

theorem fold_round_mul_spec (primes : List Nat) (hsmall : ∀ p ∈ primes, 2 ≤ p)
    (value : Nat) :
    (value : ℝ) * (primes.map fun p : Nat => (p : ℝ)/((p : ℝ)-1)).prod ≤
      ((primes.foldl (fun v p => (v*p+p-2)/(p-1)) value : Nat) : ℝ) := by
  induction primes generalizing value with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons, ← mul_assoc]
    have hp : 2 ≤ p := hsmall p (by simp)
    have hps : ∀ q ∈ ps, 2 ≤ q := fun q hq => hsmall q (by simp [hq])
    have hn : 0 ≤ (ps.map fun q : Nat => (q : ℝ)/((q : ℝ)-1)).prod := by
      apply List.prod_nonneg
      intro q hq
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
      have hz : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hps r hr
      exact div_nonneg (by positivity) (sub_nonneg.mpr (by linarith))
    exact (mul_le_mul_of_nonneg_right (round_mul_spec value p hp) hn).trans (ih hps _)


end A234519SmallCertificate

open scoped BigOperators
open A234519
namespace A234519SmallCertificate

theorem factorPrimes_set (n : ℕ) : (factorPrimes n).toFinset = n.primeFactors := by
  ext q
  simp [factorPrimes, Nat.mem_primeFactorsList']

theorem mem_factorPrimes_iff_all (n q : ℕ) : q ∈ factorPrimes n ↔ q ∈ n.primeFactors := by
  rw [← factorPrimes_set n, List.mem_toFinset]

theorem orders_set (c : ℕ) : (orders (factorPrimes c)).toFinset = orderClasses c := by
  classical
  ext r
  simp only [orders, List.mem_toFinset, List.mem_eraseDups, List.mem_append,
    List.mem_flatMap, List.mem_filter, decide_eq_true_eq, orderClasses, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_erase, mem_factorPrimes_iff_all]
  have h₂ : (factorPrimes c).contains 2 = true ↔ 2 ∈ c.primeFactors := by
    rw [List.contains_iff_mem, mem_factorPrimes_iff_all]
  by_cases hh : 2 ∈ c.primeFactors
  · simp only [h₂.mpr hh, if_true, hh, List.mem_singleton, Finset.mem_singleton]
    apply or_congr_right
    apply exists_congr
    intro q
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨h, hgt⟩
      exact ⟨by omega, h⟩
    · rintro ⟨hne, h⟩
      have := (Nat.prime_of_mem_primeFactors h).two_le
      exact ⟨h, by omega⟩
  · have ht : (factorPrimes c).contains 2 = false := Bool.eq_false_iff.mpr (mt h₂.mp hh)
    simp only [ht, Bool.false_eq_true, if_false, hh, List.not_mem_nil, Finset.notMem_empty,
      false_or]
    apply exists_congr
    intro q
    refine and_congr_right (fun _ => ?_)
    constructor
    · rintro ⟨h, hgt⟩
      exact ⟨by omega, h⟩
    · rintro ⟨hne, h⟩
      have := (Nat.prime_of_mem_primeFactors h).two_le
      exact ⟨h, by omega⟩

theorem classSupport_set (c r : ℕ) :
    (classSupport (factorPrimes c) r).toFinset = classPrimes c r := by
  classical
  ext q
  by_cases hr : r = 2
  · simp [classSupport, classPrimes, hr, mem_factorPrimes_iff_all]
  · simp [classSupport, classPrimes, hr, mem_factorPrimes_iff_all]

private theorem nodupErase (xs : List ℕ) : xs.eraseDups.Nodup := by
  have aux (n : ℕ) : ∀ l : List ℕ, l.length = n → l.eraseDups.Nodup := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l len
      cases l with
      | nil => simp
      | cons a l =>
        rw [List.eraseDups_cons, List.nodup_cons]
        refine ⟨?_, ih _ ?_ _ rfl⟩
        · simp [List.mem_eraseDups]
        · rw [← len, List.length_cons]
          exact Nat.lt_succ_of_le (List.length_filter_le _ _)
  exact aux xs.length xs rfl
private theorem factorPrimes_nodup (c : ℕ) : (factorPrimes c).Nodup :=
  nodupErase _

private theorem orders_nodup (S : List ℕ) : (orders S).Nodup :=
  nodupErase _

private theorem classSupport_nodup (c r : ℕ) : (classSupport (factorPrimes c) r).Nodup := by
  unfold classSupport
  split
  · exact factorPrimes_nodup c
  · exact (factorPrimes_nodup c).filter _

def rationalValue (f : Fraction) : ℚ := (f.1 : ℚ) / (f.2 : ℚ)

private theorem addFrac_spec (f g : Fraction) (hf : 0 < f.2) (hg : 0 < g.2) :
    0 < (addFrac f g).2 ∧ rationalValue (addFrac f g) = rationalValue f + rationalValue g := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨Nat.mul_pos hf hg, ?_⟩
  simp only [rationalValue, addFrac, Nat.cast_add, Nat.cast_mul]
  field_simp [hb, hd]

private theorem mulFrac_spec (f g : Fraction) (hf : 0 < f.2) (hg : 0 < g.2) :
    0 < (mulFrac f g).2 ∧ rationalValue (mulFrac f g) = rationalValue f * rationalValue g := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  have hb : (b : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  refine ⟨Nat.mul_pos hf hg, ?_⟩
  simp only [rationalValue, mulFrac, Nat.cast_mul]
  field_simp [hb, hd]

private theorem foldAddFrac_spec {xs : List ℕ} (f : ℕ → Fraction) (s : Fraction)
    (hs : 0 < s.2) (hf : ∀ q ∈ xs, 0 < (f q).2) :
    0 < (xs.foldl (fun g q => addFrac g (f q)) s).2 ∧
      rationalValue (xs.foldl (fun g q => addFrac g (f q)) s) =
        rationalValue s + (xs.map (fun q => rationalValue (f q))).sum := by
  induction xs generalizing s with
  | nil => simp [hs]
  | cons q qs ih =>
    have h := addFrac_spec _ _ hs (hf q (by simp))
    have ih := ih (addFrac s (f q)) h.1 (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, h.2, add_assoc]

private theorem foldMulFrac_spec {xs : List ℕ} (f : ℕ → Fraction) (s : Fraction)
    (hs : 0 < s.2) (hf : ∀ q ∈ xs, 0 < (f q).2) :
    0 < (xs.foldl (fun g q => mulFrac g (f q)) s).2 ∧
      rationalValue (xs.foldl (fun g q => mulFrac g (f q)) s) =
        rationalValue s * (xs.map (fun q => rationalValue (f q))).prod := by
  induction xs generalizing s with
  | nil => simp [hs]
  | cons q qs ih =>
    have h := mulFrac_spec _ _ hs (hf q (by simp))
    have ih := ih (mulFrac s (f q)) h.1 (fun _ h => hf _ (List.mem_cons_of_mem _ h))
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    refine ⟨ih.1, ?_⟩
    rw [ih.2, h.2, mul_assoc]

theorem classTail_spec (c r : ℕ) :
    0 < (classTail (factorPrimes c) r).2 ∧
    rationalValue (classTail (factorPrimes c) r) = 2 * classTailBound c r := by
  let init : Fraction := if r ≠ 2 && (factorPrimes c).contains r then (4,1) else (2,1)
  let f (q : ℕ) : Fraction := (Nat.log 2 q + 3 * (r - 1), Nat.log 2 q)
  have init_pos : 0 < init.2 := by unfold init; split <;> decide
  have fpos : ∀ q ∈ classSupport (factorPrimes c) r, 0 < (f q).2 := by
    intro q hq
    have hc : q ∈ classPrimes c r := by rwa [← classSupport_set, List.mem_toFinset]
    have hp := Nat.prime_of_mem_primeFactors (classPrimes_subset c r hc)
    exact Nat.log_pos (by decide) hp.two_le
  have hh := foldMulFrac_spec f init init_pos fpos
  refine ⟨hh.1, ?_⟩
  change rationalValue ((classSupport (factorPrimes c) r).foldl
    (fun val q => mulFrac val (f q)) init) = _
  rw [hh.2, ← List.prod_toFinset _ (classSupport_nodup c r), classSupport_set]
  have hf : (∏ q ∈ classPrimes c r, rationalValue (f q)) =
      ∏ q ∈ classPrimes c r, (1 + 3 * ((r - 1 : ℕ) : ℚ) / (Nat.log 2 q : ℚ)) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hl := fpos q (by rwa [← List.mem_toFinset, classSupport_set])
    have hn : (Nat.log 2 q : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
    simp [rationalValue, f]
    field_simp [hn]
  rw [hf]
  unfold classTailBound
  have hinit : rationalValue init = 2 * (if r ≠ 2 ∧ r ∈ c.primeFactors then 2 else 1) := by
    have hif :
        (decide (r ≠ 2) && (factorPrimes c).contains r) = true ↔
          r ≠ 2 ∧ r ∈ c.primeFactors := by
      simp [mem_factorPrimes_iff_all]
    unfold init
    by_cases h : r ≠ 2 ∧ r ∈ c.primeFactors
    · rw [if_pos (hif.mpr h), if_pos h]
      norm_num [rationalValue]
    · rw [if_neg (mt hif.mp h), if_neg h]
      norm_num [rationalValue]
  rw [hinit, mul_assoc]

theorem tailNumerator_spec (c : ℕ) :
    0 < (tailNumerator (factorPrimes c)).2 ∧
    rationalValue (tailNumerator (factorPrimes c)) = tailConst c := by
  have hh := foldAddFrac_spec (classTail (factorPrimes c)) (0,1) (by decide)
    (fun r _ => (classTail_spec c r).1) (xs := orders (factorPrimes c))
  refine ⟨hh.1, ?_⟩
  unfold tailNumerator
  rw [hh.2, ← List.sum_toFinset _ (orders_nodup _), orders_set]
  have hzero : rationalValue (0, 1) = 0 := by norm_num [rationalValue]
  rw [hzero, zero_add, tailConst, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => (classTail_spec c r).2

end A234519SmallCertificate

open scoped BigOperators
open A234519SmallCertificate
namespace A234519

theorem finite_head_product_bound {d b c B : ℕ} (hd : 0 < d) (hb : 1 < b) (hc : 2 ≤ c)
    (hpow : sigma (d * b) = c ^ b) :
    (∏ p ∈ b.primeFactors.filter (fun p => p ≤ B^2), (p : ℝ) / (p - 1)) ≤
      (((potentialHead (factorPrimes c) (B^2)).foldl ceilingAbundancy (2*ceilingScale) : ℕ) : ℝ) /
        ceilingScale := by
  let L := b.primeFactors.filter (fun p => p ≤ B^2)
  let xs := potentialHead (factorPrimes c) (B^2)
  let f (p : ℕ) := (p : ℝ) / (p - 1)
  have f_ge_one (p : ℕ) (hp : Nat.Prime p) : 1 ≤ f p := by
    have hh : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact (le_div_iff₀ (sub_pos.mpr hh)).mpr (by linarith)
  have hp (p : ℕ) (hp : p ∈ L) : Nat.Prime p :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hp_mem (p) (hpL : p ∈ L) (hp2 : p ≠ 2) : p ∈ xs := by
    have hpP := hp p hpL
    have hpodd : p % 2 = 1 := by
      by_contra h
      have h₂ : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp h₂).symm
    have hpow' : ArithmeticFunction.sigma 1 (d * b) = c ^ b := by
      simpa [sigma, ArithmeticFunction.sigma_one_apply] using hpow
    have hpB := (Finset.mem_filter.mp hpL).2
    exact prime_mem_potentialHead (Nat.mul_pos hd (by omega)) hc hpP hpodd
      (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpL).1) d)
      hpB hpow' (fun r hr => recoverRepunitBase_correct hpP.two_le hpB hr.one_lt)
  have hxs (p) (hp : p ∈ xs) : Nat.Prime p := potentialHead_prime hp
  have hhead := headProduct_le_list (small := L) (xs := xs) (g := f) (f := f)
    hp_mem (fun p hm => f_ge_one p (hxs p hm))
    (fun p hm => zero_le_one.trans (f_ge_one p (hp p hm))) (fun _ _ _ => le_rfl)
    (show (1 : ℝ) ≤ 2 by norm_num) (fun _ => by norm_num [f])
  have hs : (0 : ℝ) < ceilingScale := by norm_num [ceilingScale]
  apply (le_div_iff₀ hs).mpr
  calc
    (∏ p ∈ L, f p) * (ceilingScale : ℝ) ≤ 2 * (xs.map f).prod * (ceilingScale : ℝ) :=
      mul_le_mul_of_nonneg_right hhead hs.le
    _ = ((2 * ceilingScale : ℕ) : ℝ) * (xs.map f).prod := by push_cast; ring
    _ ≤ _ := fold_round_mul_spec xs (fun p hm => (hxs p hm).two_le) _

theorem finite_fine_head_tail {d b c B : ℕ} (hd : 0 < d) (hb : 1 < b) (hc : 2 ≤ c)
    (hB : 2 ≤ B) (hpow : sigma (d * b) = c ^ b)
    (hT : (tailConst c : ℝ) / (B : ℝ) < 1) :
    (sigma b : ℝ) / b <
      ((((potentialHead (factorPrimes c) (B^2)).foldl ceilingAbundancy (2*ceilingScale) : ℕ) : ℝ) /
        ceilingScale) / (1 - (tailConst c : ℝ) / (B : ℝ)) := by
  let L := b.primeFactors.filter (fun p => p ≤ B^2)
  let H := b.primeFactors.filter (fun p => ¬ p ≤ B^2)
  let f (p : ℕ) := (p : ℝ) / (p - 1)
  have hsplit : (∏ p ∈ L, f p) * (∏ p ∈ H, f p) = ∏ p ∈ b.primeFactors, f p :=
    Finset.prod_filter_mul_prod_filter_not b.primeFactors (fun p => p ≤ B^2) f
  have htail' : (∏ p ∈ H, f p) ≤ (1 - (tailConst c : ℝ) / B)⁻¹ := by
    apply tail_product_bound _ (divisor_prime_tail hd (by omega) hc hB hpow) hT
    exact fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt
  have hfH : 0 ≤ ∏ p ∈ H, f p := by
    apply Finset.prod_nonneg
    intro p hp
    have hp' : (1 : ℝ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt
    have : (0 : ℝ) < p - 1 := by linarith
    dsimp [f]
    positivity
  calc
    (sigma b : ℝ) / b < ∏ p ∈ b.primeFactors, f p := abundancy_lt_prime_product hb
    _ = (∏ p ∈ L, f p) * (∏ p ∈ H, f p) := hsplit.symm
    _ ≤ _ := by
      simpa only [L, f, div_eq_mul_inv] using
        mul_le_mul (finite_head_product_bound (B := B) hd hb hc hpow) htail' hfH (by positivity)

theorem fineCheck_sound {d b c B : ℕ} (hd : 0 < d) (hb : 1 < b) (hc : 2 ≤ c)
    (hB : 2 ≤ B) (h6 : c ≠ 6) (hpow : sigma (d * b) = c ^ b)
    (hcheck : fineCheck c B = true) : 3 * sigma b < 2 * c * b := by
  rcases hEq : tailNumerator (factorPrimes c) with ⟨num, den⟩
  let head := (potentialHead (factorPrimes c) (B^2)).foldl ceilingAbundancy (2*ceilingScale)
  have hguard : num < den * B ∧ 3*head*(den*B) ≤ 2*c*(den*B-num)*ceilingScale := by
    simpa [fineCheck, h6, hEq, head, pow_two] using hcheck
  have ht := tailNumerator_spec c
  rw [hEq] at ht
  change 0 < den ∧ (num : ℚ) / (den : ℚ) = tailConst c at ht
  have hTeq : (tailConst c : ℝ) / (B : ℝ) = (num : ℝ) / (den * B : ℕ) := by
    rw [← ht.2]
    push_cast
    rw [div_div]
  have hB0 : 0 < den * B := Nat.mul_pos ht.1 (by omega)
  have hT : (tailConst c : ℝ) / (B : ℝ) < 1 := by
    rw [hTeq]
    apply (div_lt_one (by exact_mod_cast hB0)).mpr
    exact_mod_cast hguard.1
  have h := finite_fine_head_tail hd hb hc hB hpow hT
  rw [hTeq] at h
  have hus := upper_from_guard (c := c) (head := head)
    (show 0 < ceilingScale by decide) hguard.1
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hguard.2)
  have hlt : (sigma b : ℝ) / (b : ℝ) < 2*(c : ℝ)/3 := h.trans_le hus
  have hb' : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hh := (div_lt_iff₀ hb').mp hlt
  have : (3 : ℝ) * (sigma b : ℝ) < 2 * (c : ℝ) * (b : ℝ) := by linarith
  exact_mod_cast this

theorem fineWitness_ge_of_check {c : ℕ} (h : fineCheck c (fineWitness c) = true) :
    2 ≤ fineWitness c := by
  have h0 : fineWitness c ≠ 0 := by
    intro hzero
    simp [hzero, fineCheck] at h
  have h1 : fineWitness c ≠ 1 := by
    intro hone
    unfold fineWitness at hone
    split_ifs at hone <;> omega
  omega
end A234519

open scoped BigOperators
open A234519SmallCertificate

namespace A234519

theorem finite_coarse_abundancy {d b c : Nat} (hd : 0 < d) (hb : 1 < b) (hc : 2 ≤ c)
    (hpow : sigma (d*b) = c^b) (hcert : coarse c = true) :
    (sigma b : ℝ)/b < (2*c : ℝ)/3 := by
  obtain ⟨k, hk, hck⟩ := List.any_eq_true.mp (show
    (List.range' 1 6).any (coarseCheck c (tailNumerator (factorPrimes c))) = true from hcert)
  obtain ⟨j, hj, hjk⟩ := List.mem_range'.mp hk
  have hk1 : 1 ≤ k := by omega
  let B : Nat := 10^k
  let N := (tailNumerator (factorPrimes c)).1
  let D := (tailNumerator (factorPrimes c)).2
  let H := 3+56*k
  have hB : 2 ≤ B :=
    (by decide : 2 ≤ 10^1).trans (Nat.pow_le_pow_right (by decide) hk1)
  have hguards : N < D*B ∧ 3*H*(D*B) ≤ 2*c*(D*B-N) := by
    simpa [coarseCheck, N, D, B, H] using hck
  have hRat : (tailConst c : ℝ) = (N : ℝ)/D := by
    have h := congrArg (fun z : ℚ => (z : ℝ)) (tailNumerator_spec c).2
    simpa [rationalValue, N, D] using h.symm
  let T : ℝ := (tailConst c : ℝ)/B
  have hT : T = (N : ℝ)/((D*B : Nat) : ℝ) := by
    dsimp [T]
    rw [hRat, div_div, Nat.cast_mul]
  have hTlt : T < 1 := by
    rw [hT]
    have hpos : (0 : ℝ) < ((D*B : Nat) : ℝ) := by exact_mod_cast (by omega : 0 < D*B)
    exact (div_lt_one hpos).2 (by exact_mod_cast hguards.1)
  have hlog : Real.log ((B^2 : Nat) : ℝ) ≤ (14/3 : ℝ)*k := by
    change Real.log (((10^k)^2 : Nat) : ℝ) ≤ _
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have hm := mul_le_mul_of_nonneg_left certificate_log_ten (show (0 : ℝ) ≤ k by positivity)
    linarith
  have hhead : (∏ p ∈ (B^2+1).primesBelow, (1-((p : ℕ) : ℝ)⁻¹)⁻¹) ≤ H := by
    have hBB : 2 ≤ B^2 :=
      (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hB _)
    apply (primeProduct_le (B^2) hBB).trans
    dsimp [H]
    push_cast at hlog ⊢
    linarith only [hlog]
  have hUpper : (H : ℝ)/(1-T) ≤ (2*c : ℝ)/3 := by
    rw [hT]
    simpa using
      (upper_from_guard (head := H) (scale := 1) (by decide) hguards.1
        (by simpa only [Nat.mul_one] using hguards.2))
  calc
    (sigma b : ℝ)/b <
        (∏ p ∈ (B^2+1).primesBelow, (1-((p : ℕ) : ℝ)⁻¹)⁻¹) / (1 - T) :=
      all_prime_head_tail_bound hb hTlt (divisor_prime_tail hd (by omega) hc hB hpow)
    _ ≤ (H : ℝ)/(1 - T) := div_le_div_of_nonneg_right hhead (sub_pos.mpr hTlt).le
    _ ≤ (2*c : ℝ)/3 := hUpper

end A234519

open scoped BigOperators
namespace A234519

private theorem six_prime_dvd {q : ℕ} (hq : q.Prime) (hd : q ∣ 6) : q = 2 ∨ q = 3 := by
  have hd' : q ∣ 2 * 3 := hd
  rcases hq.dvd_mul.mp hd' with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp h)

private theorem sum_six_smooth_inv (M : Finset ℕ) (hpos : ∀ m ∈ M, m ≠ 0)
    (hs : ∀ m ∈ M, m.primeFactors ⊆ ({2,3} : Finset ℕ)) :
    ∑ m ∈ M, (m : ℝ)⁻¹ ≤ 3 := by
  classical
  let cap (q : ℕ) := M.sup fun m => m.factorization q
  have hcap (m : ℕ) (hm : m ∈ M) (q : ℕ) (_ : q ∈ ({2,3} : Finset ℕ)) :
      m.factorization q ≤ cap q := Finset.le_sup (f := fun m => m.factorization q) hm
  have hb := smoothPowSum_le_box M {2,3} cap (-1) hpos hs hcap
  simp only [Real.rpow_neg_one] at hb
  apply hb.trans
  have hw (q : ℕ) (hq : 1 < q) :
      ∑ i ∈ Finset.range (cap q + 1), ((q : ℝ)⁻¹) ^ i ≤ (1-(q : ℝ)⁻¹)⁻¹ := by
    have hq' : 1 < (q : ℝ) := by exact_mod_cast hq
    have hcut : (0 : ℝ) < 1 - (q : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq')
    rw [← one_div (1 - (q : ℝ)⁻¹), le_div_iff₀ hcut, geom_sum_mul_neg]
    have hn : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ (cap q + 1) := by positivity
    linarith
  calc
    _ ≤ ∏ q ∈ ({2,3} : Finset ℕ), (1-(q : ℝ)⁻¹)⁻¹ := by
      apply Finset.prod_le_prod
      · intro q hq; positivity
      · intro q hq
        apply hw
        simp at hq
        omega
    _ = _ := by norm_num

private theorem squarefree_six_factor {b n p u : ℕ} (hb : 0 < b) (hn : 0 < n) (hbn : b ∣ n)
    (hp : p.Prime) (hpd : p ∣ b) (hpow : ArithmeticFunction.sigma 1 n = 6 ^ u) :
    b.factorization p = 1 ∧ p + 1 ∣ 6 ^ u := by
  have hpn := hpd.trans hbn
  have hnf := factorization_eq_one_of_sigma_six_pow hn hp hpn hpow
  have hex := (Nat.factorization_le_iff_dvd hb.ne' hn.ne').2 hbn p
  have hpos := hp.factorization_pos_of_dvd hb.ne' hpd
  have hg := geom_factorization_dvd_sigma hn hp hpn
  rw [hnf, geom_two, hpow] at hg
  exact ⟨by omega, hg⟩

private theorem six_tail_reciprocal {b n u : ℕ} (hb : 0 < b) (hn : 0 < n) (hbn : b ∣ n)
    (hpow : ArithmeticFunction.sigma 1 n = 6 ^ u) :
    ∑ p ∈ b.primeFactors.filter (fun p => 11 < p), (1 / ((p : ℝ)+1)) ≤ 3/8 := by
  classical
  let T := b.primeFactors.filter (fun p => 11 < p)
  let f (p : ℕ) := (p+1)/2
  let S := T.image f
  let F : Finset ℕ := {1,2,3,4,6}
  have hp (p : ℕ) (h : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h).1
  have hlo (p : ℕ) (h : p ∈ T) : 11 < p := (Finset.mem_filter.mp h).2
  have hf (p : ℕ) (h : p ∈ T) : 2 * f p = p + 1 := by
    apply Nat.mul_div_cancel'
    have hh := hlo p h
    obtain ⟨j, hj⟩ := (hp p h).odd_of_ne_two (by omega)
    exact ⟨j+1, by omega⟩
  have hinj : Set.InjOn f T := by
    intro p hp q hq h
    have he := (hf p hp).symm.trans ((congrArg (2*·) h).trans (hf q hq))
    omega
  have hmlo (m : ℕ) (hm : m ∈ S) : 6 < m := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    have hh := hlo p hp
    have he := hf p hp
    omega
  have hF (m : ℕ) (hm : m ∈ F) : m ≤ 6 := by
    simp [F] at hm
    omega
  have hDisj : Disjoint S F := Finset.disjoint_left.mpr fun m hm1 hm2 =>
    (not_lt_of_ge (hF m hm2)) (hmlo m hm1)
  have hM0 (m : ℕ) (hm : m ∈ S ∪ F) : m ≠ 0 := by
    rcases Finset.mem_union.mp hm with hm | hm
    · have h := hmlo m hm; omega
    · simp [F] at hm; omega
  have hMs (m : ℕ) (hm : m ∈ S ∪ F) : m.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    rcases Finset.mem_union.mp hm with hm | hm
    · obtain ⟨p, hpt, rfl⟩ := Finset.mem_image.mp hm
      intro q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hpb := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpt).1
      have hpdiv := (squarefree_six_factor hb hn hbn (hp p hpt) hpb hpow).2
      have hfm : f p ∣ p+1 := ⟨2, by rw [← hf p hpt, mul_comm]⟩
      have hq6 := hqprime.dvd_of_dvd_pow (hqd.trans (hfm.trans hpdiv))
      simpa using six_prime_dvd hqprime hq6
    · have hmd : m ∣ 12 := by
        simp [F] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
      intro q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ 2 * 6 := (Nat.dvd_of_mem_primeFactors hq).trans hmd
      rcases hqprime.dvd_mul.mp hqd with h | h
      · simp [(Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h]
      · simpa using six_prime_dvd hqprime h
  have hbox := sum_six_smooth_inv (S ∪ F) hM0 hMs
  rw [Finset.sum_union hDisj] at hbox
  have hFsum : ∑ m ∈ F, (m : ℝ)⁻¹ = 9/4 := by norm_num [F]
  rw [hFsum] at hbox
  change ∑ p ∈ T, (1 / ((p : ℝ)+1)) ≤ 3/8
  calc
    _ = (1/2 : ℝ) * ∑ m ∈ S, (m : ℝ)⁻¹ := by
      rw [Finset.mul_sum, show S = T.image f from rfl, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      have hcast : 2 * (f p : ℝ) = (p : ℝ) + 1 := by exact_mod_cast hf p hp
      rw [← hcast, one_div, mul_inv, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    _ ≤ _ := by linarith

/-- If σ(n) is a power of six, every positive divisor has abundancy less than five. -/
theorem sigma_six_pow_divisor_lt_five {b n u : ℕ} (hb : 0 < b) (hn : 0 < n) (hbn : b ∣ n)
    (hpow : ArithmeticFunction.sigma 1 n = 6 ^ u) : ArithmeticFunction.sigma 1 b < 5*b := by
  classical
  let P := b.primeFactors
  let H := P.filter (fun p => p ≤ 11)
  let T := P.filter (fun p => 11 < p)
  let A : Finset ℕ := {2,3,5,7,11}
  let v (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) + 1)
  have hv (p : ℕ) : 0 ≤ v p ∧ v p ≤ 1 := by
    have hd : (0 : ℝ) < (p : ℝ)+1 := by positivity
    have hc : (1 : ℝ) ≤ (p : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
    have hz : (0 : ℝ) ≤ 1 / ((p : ℝ)+1) := by positivity
    have h1 := (div_le_one hd).mpr hc
    exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hHA : H ⊆ A := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hle : p ≤ 11 := (Finset.mem_filter.mp hp).2
    have hlo := hpr.two_le
    interval_cases p <;> (try norm_num [A]) <;> norm_num at hpr
  have hH : (385/1152 : ℝ) ≤ ∏ p ∈ H, v p := by
    have hh := Finset.prod_le_prod_of_subset_of_le_one (f := v) hHA (fun p _ => (hv p).1)
      (fun p _ _ => (hv p).2)
    have hA : (∏ p ∈ A, v p) = (385/1152 : ℝ) := by norm_num [A, v]
    rw [hA] at hh
    exact hh
  have hT : (5/8 : ℝ) ≤ ∏ p ∈ T, v p := by
    have htail := six_tail_reciprocal hb hn hbn hpow
    have hh := one_sub_sum_le_prod_one_sub T (fun p => 1 / ((p : ℝ) + 1))
      (fun p _ => ⟨by positivity, (div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) p])⟩)
    change (1 - ∑ p ∈ T, (1 / ((p : ℝ)+1))) ≤ ∏ p ∈ T, v p at hh
    change ∑ p ∈ T, (1 / ((p : ℝ)+1)) ≤ 3/8 at htail
    linarith
  have hsix (p : ℕ) (hp : p ∈ P) : b.factorization p = 1 :=
    (squarefree_six_factor hb hn hbn (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) hpow).1
  have hbprod : ∏ p ∈ P, p = b := by
    calc
      _ = ∏ p ∈ P, p ^ b.factorization p :=
        Finset.prod_congr rfl (fun p hp => by rw [hsix p hp, pow_one])
      _ = b := (Nat.prod_primeFactors_pow_factorization (n := b) hb.ne').symm
  have hsprod : ArithmeticFunction.sigma 1 b = P.prod (fun p => p + 1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hb.ne']
    simp only [mul_one]
    change P.prod (fun p => geom p (b.factorization p + 1)) = P.prod (fun p => p + 1)
    apply Finset.prod_congr rfl
    intro p hp
    rw [hsix p hp, geom_two]
  have hvprod : (∏ p ∈ P, v p) = (b : ℝ) / (ArithmeticFunction.sigma 1 b : ℝ) := by
    calc
      _ = ∏ p ∈ P, (p : ℝ) / ((p : ℝ)+1) := by
        apply Finset.prod_congr rfl
        intro p _
        unfold v
        field_simp
        ring
      _ = _ := by
        rw [Finset.prod_div_distrib, ← Nat.cast_prod, hbprod, hsprod]
        congr 1
        rw [Nat.cast_prod]
        simp only [Nat.cast_add, Nat.cast_one]
  have hsplit : (∏ p ∈ H, v p) * (∏ p ∈ T, v p) = ∏ p ∈ P, v p := by
    have h := Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ 11) v
    simpa [H, T, not_le] using h
  have hlow : (1/5 : ℝ) < (b : ℝ) / (ArithmeticFunction.sigma 1 b : ℝ) := by
    rw [← hvprod, ← hsplit]
    exact (by norm_num : (1/5 : ℝ) < (385/1152)*(5/8)).trans_le
      (mul_le_mul hH hT (by norm_num) (le_trans (by norm_num) hH))
  have hspos : (0 : ℝ) < (ArithmeticFunction.sigma 1 b : ℝ) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr hb)
  have h := (lt_div_iff₀ hspos).mp hlow
  have hcast : (ArithmeticFunction.sigma 1 b : ℝ) < 5*(b : ℝ) := by linarith
  exact_mod_cast hcast

end A234519

namespace A234519

theorem two_or_four_divisor_bounds {d a b c : ℕ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hc : c = 2 ∨ c = 4) (hda : sigma (d * a) = c ^ a)
    (hdb : sigma (d * b) = c ^ b) : Odd a ∧ Odd b ∧ sigma b < 2 * b := by
  have pow_two (x : ℕ) {y : ℕ} (hy : sigma y = c ^ x) :
      ∃ u : ℕ, ArithmeticFunction.sigma 1 y = 2 ^ u := by
    rcases hc with rfl | rfl
    · exact ⟨x, by simpa [ArithmeticFunction.sigma_one_apply, sigma] using hy⟩
    · have h4 : (4 : ℕ) = 2 ^ 2 := by decide
      rw [h4, ← pow_mul] at hy
      exact ⟨2 * x, by simpa [ArithmeticFunction.sigma_one_apply, sigma] using hy⟩
  obtain ⟨ua, hua⟩ := pow_two a hda
  obtain ⟨ub, hub⟩ := pow_two b hdb
  obtain ⟨_, ha'⟩ := sigma_two_pow_of_dvd ha (Nat.mul_pos hd ha) ⟨d, mul_comm _ _⟩ hua
  obtain ⟨_, hb'⟩ := sigma_two_pow_of_dvd hb (Nat.mul_pos hd hb) ⟨d, mul_comm _ _⟩ hub
  refine ⟨odd_of_sigma_two_pow ha ha', odd_of_sigma_two_pow hb hb', ?_⟩
  simpa [ArithmeticFunction.sigma_one_apply, sigma] using sigma_two_pow_lt_twice hb hb'
/-- Assemble the remaining abundancy estimates into the exact injectivity claim. -/
theorem injective_of_bounds
    (hsix : ∀ d b : ℕ, 0 < d → 2 ≤ b → sigma (d * b) = 6 ^ b → sigma b < 5 * b)
    (hregular : ∀ d b c : ℕ, 0 < d → 2 ≤ b → 3 ≤ c → c ≠ 4 → c ≠ 6 →
      sigma (d * b) = c ^ b → 3 * sigma b < 2 * c * b) :
    ∀ m n : ℕ, 0 < m → 0 < n → k m = k n → m = n := by
  intro m n hm hn h
  wlog hmn : m ≤ n generalizing m n
  · exact (this n m hn hm h.symm (by omega)).symm
  by_contra hne
  have hmn' : m < n := by omega
  let d := m.gcd n
  let a := m / d
  let b := n / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hm
  have ha : 0 < a := Nat.div_gcd_pos_of_pos_left _ hm
  have hma : d * a = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hnb : d * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hab : a < b := Nat.lt_of_mul_lt_mul_left (by rw [hma, hnb]; exact hmn')
  obtain ⟨c, hc, hml, hnl⟩ := collision_powers hm hn h
  change sigma m = c ^ a at hml
  change sigma n = c ^ b at hnl
  have hc2 : 2 ≤ c := by
    by_contra hc2
    have hc1 : c = 1 := by omega
    rw [hc1, one_pow] at hnl
    have := sigma_gt_self (show 1 < n by omega)
    omega
  have hm2 : 2 ≤ m := by
    by_contra hm2
    have hm1 : m = 1 := by omega
    rw [hm1] at hml
    have hs : sigma 1 = 1 := by decide
    rw [hs] at hml
    have hc_le := (Nat.le_pow (a := c) ha)
    omega
  have hml' : sigma (d * a) = c ^ a := hma ▸ hml
  have hnl' : sigma (d * b) = c ^ b := hnb ▸ hnl
  have ha2 : 2 ≤ a := by
    by_contra ha2
    have ha1 : a = 1 := by omega
    have hd2 : 1 < d := by rw [ha1, mul_one] at hma; omega
    rw [ha1, mul_one, pow_one] at hml'
    have hstrict := no_multiple_collision hd2 (show 1 < b by omega)
    rw [hnl', hml'] at hstrict
    exact (lt_irrefl _) hstrict
  have hg := reduced_gap_bound hd ha hab.le hml' hnl'
  by_cases h24 : c = 2 ∨ c = 4
  · obtain ⟨hao, hbo, hs⟩ := two_or_four_divisor_bounds hd ha (ha.trans hab) h24 hml' hnl'
    obtain ⟨u, hu⟩ := hao
    obtain ⟨v, hv⟩ := hbo
    exact incompatible_abundancy_gap_ge_two ha2 (by omega) hc2 hg hs
  · by_cases h6 : c = 6
    · subst c
      exact incompatible_abundancy_six ha2 hab hg (hsix d b hd (by omega) hnl')
    · exact incompatible_abundancy ha2 hab hc2 hg
        (hregular d b c hd (by omega) (by omega) (by tauto) h6 hnl')

end A234519

namespace A234519
open A234519SmallCertificate

theorem full_injective : ∀ m n : ℕ, 0 < m → 0 < n → k m = k n → m = n := by
  apply injective_of_bounds
  · intro d b hd hb hpow
    have hpow' : ArithmeticFunction.sigma 1 (d * b) = 6 ^ b := by
      simpa [sigma, ArithmeticFunction.sigma_one_apply] using hpow
    have hb' : 0 < b := by omega
    simpa [sigma, ArithmeticFunction.sigma_one_apply] using
      sigma_six_pow_divisor_lt_five hb' (Nat.mul_pos hd hb') (dvd_mul_left b d) hpow'
  · intro d b c hd hb hc hc4 hc6 hpow
    by_cases hbig : 1024 ≤ c
    · exact large_base_abundancy hd hb hbig hpow
    · have hcheck := small_checks c hc (by omega)
      have hcases : c = 4 ∨ coarse c = true ∨ fineCheck c (fineWitness c) = true := by
        simpa [checkSmall, Bool.or_eq_true, or_assoc] using hcheck
      rcases hcases with h4 | hcoarse | hfine
      · exact (hc4 h4).elim
      · have hlt := finite_coarse_abundancy hd (by omega) (by omega) hpow hcoarse
        have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
        have h := (div_lt_iff₀ hb0).mp hlt
        have : (3 : ℝ) * (sigma b : ℝ) < 2 * (c : ℝ) * (b : ℝ) := by linarith
        exact_mod_cast this
      · exact fineCheck_sound hd (by omega) (by omega) (fineWitness_ge_of_check hfine) hc6 hpow hfine

end A234519

theorem OMA.solution : type_of% @OMA.S_oeis_a234519.main := by
  exact A234519.full_injective
