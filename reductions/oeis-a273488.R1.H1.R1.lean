import OMAReductions.R_oeis_a273488_R1

namespace OMA.R_oeis_a273488_R1_H1_R1

private theorem cubeModNine (u v : ℤ) (h : u ≡ v [ZMOD 3]) :
    u ^ 3 ≡ v ^ 3 [ZMOD 9] := by
  obtain ⟨k, hk⟩ := h.dvd
  have hv : v = u + 3 * k := by omega
  apply Int.modEq_of_dvd
  refine ⟨k * (u ^ 2 + 3 * u * k + 3 * k ^ 2), ?_⟩
  rw [hv]
  ring

private theorem liftDigit (x c r y m : ℤ) (hm : 0 < m) (hm3 : 3 ∣ m)
    (hy0 : 0 ≤ y) (hy : y < m) (hy3 : y % 3 ≠ 0)
    (h : x ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ r [ZMOD 3 * m]) :
    ∃ v : ℤ, 0 ≤ v ∧ v < 3 * m ∧ v % 3 ≠ 0 ∧
      (x ^ 3 + 5 * v ^ 3 + 24 * (c - v) ^ 3 ≡ r [ZMOD 9 * m]) := by
  let f := fun w : ℤ => x ^ 3 + 5 * w ^ 3 + 24 * (c - w) ^ 3
  change f y ≡ r [ZMOD 3 * m] at h
  obtain ⟨k, hk⟩ := hm3
  obtain ⟨q, hq⟩ := h.dvd
  let d : ℤ := (2 * q) % 3
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by decide)
  have hd3 : d < 3 := Int.emod_lt_of_pos _ (by decide)
  have hq3 : 3 ∣ q - 2 * d := by dsimp [d]; omega
  obtain ⟨l, hl⟩ := hq3
  have hderiv : 3 ∣ 5 * y ^ 2 - 24 * (c - y) ^ 2 - 2 := by
    have hyclass : y % 3 = 1 ∨ y % 3 = 2 := by omega
    obtain hy1 | hy2 := hyclass
    · have he : y = 3 * (y / 3) + 1 := by omega
      refine ⟨15 * (y / 3) ^ 2 + 10 * (y / 3) + 1 - 8 * (c - y) ^ 2, ?_⟩
      conv_lhs => rw (occs := .pos [1]) [he]
      ring
    · have he : y = 3 * (y / 3) + 2 := by omega
      refine ⟨15 * (y / 3) ^ 2 + 20 * (y / 3) + 6 - 8 * (c - y) ^ 2, ?_⟩
      conv_lhs => rw (occs := .pos [1]) [he]
      ring
  obtain ⟨u, hu⟩ := hderiv
  let v := y + d * m
  have hv0 : 0 ≤ v := add_nonneg hy0 (mul_nonneg hd0 hm.le)
  have hvlt : v < 3 * m := by
    have hh : d * m ≤ 2 * m := mul_le_mul_of_nonneg_right (by omega) hm.le
    dsimp [v]
    omega
  have hvEq : y ≡ v [ZMOD 3] := by
    apply Int.modEq_of_dvd
    refine ⟨d * k, ?_⟩
    dsimp [v]
    rw [hk]
    ring
  have hv3 : v % 3 ≠ 0 := by rwa [← hvEq]
  have hshift : f v ≡ f y + 2 * d * (3 * m) [ZMOD 9 * m] := by
    apply Int.modEq_of_dvd
    refine ⟨-(d * u + d ^ 2 * k * (5 * y + 24 * (c - y)) -
      19 * d ^ 3 * k ^ 2), ?_⟩
    calc
      f y + 2 * d * (3 * m) - f v =
          -3 * d * m * (5 * y ^ 2 - 24 * (c - y) ^ 2 - 2) -
          3 * d ^ 2 * m ^ 2 * (5 * y + 24 * (c - y)) + 19 * d ^ 3 * m ^ 3 := by
        dsimp [f, v]
        ring
      _ = _ := by rw [hu, hk]; ring
  have hres : f y + 2 * d * (3 * m) ≡ r [ZMOD 9 * m] := by
    apply Int.modEq_of_dvd
    refine ⟨l, ?_⟩
    calc
      r - (f y + 2 * d * (3 * m)) = (r - f y) - 2 * d * (3 * m) := by ring
      _ = (3 * m) * (q - 2 * d) := by rw [hq]; ring
      _ = _ := by rw [hl]; ring
  exact ⟨v, hv0, hvlt, hv3, hshift.trans hres⟩

private theorem liftDigits (x c r y : ℤ) (hy0 : 0 ≤ y) (hy : y < 3) (hy3 : y % 3 ≠ 0)
    (h : x ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ r [ZMOD 9])
    (j : ℕ) (hj : 0 < j) :
    ∃ v : ℤ, 0 ≤ v ∧ v < 3 ^ j ∧ v % 3 ≠ 0 ∧
      (x ^ 3 + 5 * v ^ 3 + 24 * (c - v) ^ 3 ≡ r [ZMOD 3 ^ (j + 1)]) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hz : j = 0
    · subst j
      exact ⟨y, hy0, hy, hy3, h⟩
    have hj' : 0 < j := by omega
    obtain ⟨v, hv0, hv, hv3, hbase⟩ := ih hj'
    have hpow : (3 : ℤ) ^ (j + 1) = 3 * 3 ^ j := by rw [pow_succ, mul_comm]
    rw [hpow] at hbase
    obtain ⟨w, hw0, hw, hw3, hwEq⟩ := liftDigit x c r v (3 ^ j) (by positivity)
      (dvd_pow_self 3 hj'.ne') hv0 hv hv3 hbase
    have hnext : (3 : ℤ) ^ (j + 1 + 1) = 9 * 3 ^ j := by rw [pow_succ, hpow]; ring
    exact ⟨w, hw0, hpow.symm ▸ hw, hw3, hnext.symm ▸ hwEq⟩

private theorem residueSeed (r : ℤ) :
    ∃ d b y : ℤ, 0 ≤ d ∧ d ≤ 2 ∧ 0 < y ∧ y < 3 ∧
      ((b ^ 3 + d) ^ 3 + 5 * y ^ 3 + 24 * (-d - y) ^ 3 ≡ r [ZMOD 9]) := by
  generalize hr : r % 9 = s
  have hs0 : 0 ≤ s := hr ▸ Int.emod_nonneg _ (by decide)
  have hs9 : s < 9 := hr ▸ Int.emod_lt_of_pos _ (by decide)
  interval_cases s
  · exact ⟨0, 1, 1, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨0, 0, 2, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨1, 0, 1, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨2, 1, 1, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨2, 0, 2, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨0, 0, 1, by decide, by decide, by decide, by decide, hr.symm⟩

private theorem threeCubes (a : ℕ) (ha : 6 ≤ a) :
    ∃ u : ℕ, 3 ^ a ≤ u ^ 3 ∧ (u + 2) ^ 3 + 2 < 2 * 3 ^ a := by
  by_cases he : a = 6
  · subst a
    exact ⟨9, by decide, by decide⟩
  let n : ℕ := 3 ^ a
  have hn : 2187 ≤ n := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 7 ≤ a)
  have hex : ∃ t : ℕ, n ≤ t ^ 3 := ⟨n, le_self_pow₀ (by omega) (by decide)⟩
  let t := Nat.find hex
  have ht : n ≤ t ^ 3 := Nat.find_spec hex
  have ht13 : 13 ≤ t := by
    by_contra hh
    have ht12 : t ≤ 12 := by omega
    have hle : t ^ 3 ≤ (12 : ℕ) ^ 3 := Nat.pow_le_pow_left ht12 _
    omega
  have hmin : (t - 1) ^ 3 < n :=
    Nat.lt_of_not_ge (Nat.find_min hex (by omega : t - 1 < t))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ht13
  refine ⟨t, ht, ?_⟩
  change (t + 2) ^ 3 + 2 < 2 * n
  rw [hk] at hmin ⊢
  have hpred : 13 + k - 1 = 12 + k := by omega
  rw [hpred] at hmin
  have hpoly : (13 + k + 2) ^ 3 + 1 ≤ 2 * (12 + k) ^ 3 := by
    nlinarith [Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 2)]
  omega

private theorem rootInClass (u : ℕ) (b : ℤ) :
    ∃ t : ℕ, u ≤ t ∧ t ≤ u + 2 ∧ ((t : ℤ) ≡ b [ZMOD 3]) := by
  let k := (b - (u : ℤ)) % 3
  have hk0 : 0 ≤ k := Int.emod_nonneg _ (by decide)
  have hk3 : k < 3 := Int.emod_lt_of_pos _ (by decide)
  have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
  have hk2 : k.toNat ≤ 2 := by omega
  refine ⟨u + k.toNat, by omega, by omega, Int.modEq_of_dvd ?_⟩
  refine ⟨(b - (u : ℤ)) / 3, ?_⟩
  push_cast
  rw [hcast]
  dsimp [k]
  omega

private theorem boundedLift (a r t : ℕ) (c y : ℤ) (ha : 2 ≤ a) (hr : r < 3 ^ a)
    (hx0 : 0 ≤ (t : ℤ) ^ 3 - c) (hxlt : (t : ℤ) ^ 3 - c < 3 ^ a)
    (hc0 : (3 : ℤ) ^ a ≤ 3 * c + 3) (hclt : c ≤ (3 : ℤ) ^ a)
    (hy0 : 0 < y) (hy3 : y < 3)
    (hbase : ((t : ℤ) ^ 3 - c) ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ (r : ℤ) [ZMOD 9]) :
    ∃ x y z : ℕ, x < 3 ^ a ∧ y < 3 ^ a ∧ z < 3 ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 3 ^ a = r := by
  let n : ℤ := 3 ^ a
  let x := (t : ℤ) ^ 3 - c
  change n ≤ 3 * c + 3 at hc0
  change c ≤ n at hclt
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨v, hv0, hv, hv3, hval⟩ := liftDigits x c (r : ℤ) y hy0.le hy3
    (by omega) hbase j (by omega)
  have hn3 : n = 3 * (3 : ℤ) ^ j := by dsimp [n]; rw [hj, pow_succ, mul_comm]
  have hm : 0 < (3 : ℤ) ^ j := by positivity
  have hvpos : 0 < v := by
    by_contra h
    have hvz : v = 0 := by omega
    exact hv3 (by simp [hvz])
  let z := c - v
  have hz0 : 0 ≤ z := by dsimp [z]; omega
  have hzlt : z < n := by dsimp [z]; omega
  have hvlt : v < n := by omega
  have hncast : ((3 ^ a : ℕ) : ℤ) = n := by push_cast; rfl
  have hxc : (x.toNat : ℤ) = x := Int.toNat_of_nonneg hx0
  have hvc : (v.toNat : ℤ) = v := Int.toNat_of_nonneg hv0
  have hzc : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
  refine ⟨x.toNat, v.toNat, z.toNat, ?_, ?_, ?_, ⟨t, ?_⟩, ?_⟩
  · exact_mod_cast (show (x.toNat : ℤ) < ((3 ^ a : ℕ) : ℤ) by rwa [hxc, hncast])
  · exact_mod_cast (show (v.toNat : ℤ) < ((3 ^ a : ℕ) : ℤ) by rwa [hvc, hncast])
  · exact_mod_cast (show (z.toNat : ℤ) < ((3 ^ a : ℕ) : ℤ) by rwa [hzc, hncast])
  · apply Int.ofNat.inj
    change ((x.toNat + v.toNat + z.toNat : ℕ) : ℤ) = ((t ^ 3 : ℕ) : ℤ)
    push_cast
    rw [hxc, hvc, hzc]
    dsimp [x, z]
    ring
  · have hmodulus : (3 : ℤ) ^ (j + 1) = n := by dsimp [n]; rw [hj]
    have hinteger : (x ^ 3 + 5 * v ^ 3 + 24 * z ^ 3) % n = (r : ℤ) % n := by
      rw [← hmodulus]
      exact hval
    have hri : (r : ℤ) < n := by dsimp [n]; exact_mod_cast hr
    rw [Int.emod_eq_of_lt (by positivity) hri] at hinteger
    apply Int.ofNat.inj
    change (((x.toNat ^ 3 + 5 * v.toNat ^ 3 + 24 * z.toNat ^ 3) % 3 ^ a : ℕ) : ℤ) = (r : ℤ)
    push_cast
    rw [hxc, hvc, hzc]
    exact hinteger

private theorem powerOfThreeLarge (a r : ℕ) (ha : 6 ≤ a) (hr : r < 3 ^ a) :
    ∃ x y z : ℕ, x < 3 ^ a ∧ y < 3 ^ a ∧ z < 3 ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 3 ^ a = r := by
  obtain ⟨u, hu, hu'⟩ := threeCubes a ha
  obtain ⟨d, b, y, hd0, hd2, hy0, hy3, hseed⟩ := residueSeed (r : ℤ)
  obtain ⟨t, ht0, ht1, htmod⟩ := rootInClass u b
  let n : ℤ := 3 ^ a
  let c := n - d
  let x := (t : ℤ) ^ 3 - c
  have hlowNat : (3 : ℕ) ^ a ≤ t ^ 3 := hu.trans (Nat.pow_le_pow_left ht0 _)
  have hhighNat : t ^ 3 + 2 < 2 * (3 : ℕ) ^ a :=
    (Nat.add_le_add_right (Nat.pow_le_pow_left ht1 3) 2).trans_lt hu'
  have hlow : n ≤ (t : ℤ) ^ 3 := by dsimp [n]; exact_mod_cast hlowNat
  have hhigh : (t : ℤ) ^ 3 + 2 < 2 * n := by dsimp [n]; exact_mod_cast hhighNat
  have hx0 : 0 ≤ x := by dsimp [x, c]; omega
  have hxlt : x < n := by dsimp [x, c]; omega
  have hnmod : n ≡ 0 [ZMOD 3] := by
    exact (Int.modEq_zero_iff_dvd).2 (dvd_pow_self 3 (by omega : a ≠ 0))
  have hcmod : c ≡ -d [ZMOD 3] := by
    simpa only [zero_sub] using hnmod.sub (Int.ModEq.refl d)
  have hxmod : x ≡ b ^ 3 + d [ZMOD 3] := by
    simpa only [sub_neg_eq_add] using (htmod.pow 3).sub hcmod
  have hzmod : c - y ≡ -d - y [ZMOD 3] := hcmod.sub (Int.ModEq.refl y)
  have hbase : x ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ (r : ℤ) [ZMOD 9] :=
    (((cubeModNine _ _ hxmod).add (cubeModNine _ _ (Int.ModEq.refl y) |>.mul_left 5)).add
      (cubeModNine _ _ hzmod |>.mul_left 24)).trans hseed
  have hc0 : n ≤ 3 * c + 3 := by dsimp [c]; omega
  have hclt : c ≤ n := by dsimp [c]; omega
  exact boundedLift a r t c y (by omega) hr hx0 hxlt hc0 hclt hy0 hy3 hbase

private theorem intermediateSeed (n r : ℤ) (hn : n = 81 ∨ n = 243) :
    ∃ (t : ℕ) (c y : ℤ), 0 ≤ (t : ℤ) ^ 3 - c ∧ (t : ℤ) ^ 3 - c < n ∧
      n ≤ 3 * c + 3 ∧ c ≤ n ∧ 0 < y ∧ y < 3 ∧
      (((t : ℤ) ^ 3 - c) ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ r [ZMOD 9]) := by
  generalize hr : r % 9 = s
  have hs0 : 0 ≤ s := hr ▸ Int.emod_nonneg _ (by decide)
  have hs9 : s < 9 := hr ▸ Int.emod_lt_of_pos _ (by decide)
  rcases hn with rfl | rfl <;> interval_cases s
  · exact ⟨4, 63, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨3, 27, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨4, 63, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨3, 26, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 80, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨3, 26, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 79, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨4, 64, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨3, 27, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 123, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨6, 216, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 125, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨6, 215, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 125, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨6, 215, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 124, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 123, 1, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩
  · exact ⟨5, 124, 2, by decide, by decide, by decide, by decide, by decide, by decide, hr.symm⟩

private theorem powerOfThreeSmall (a r : ℕ) (ha0 : 0 < a) (ha : a < 4) (hr : r < 3 ^ a) :
    ∃ x y z : ℕ, x < 3 ^ a ∧ y < 3 ^ a ∧ z < 3 ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 3 ^ a = r := by
  interval_cases a <;> norm_num at hr <;> interval_cases r
  · exact ⟨0, 0, 0, by decide, by decide, by decide, ⟨0, by decide⟩, by decide⟩
  · exact ⟨1, 0, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 1, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 0, 0, by decide, by decide, by decide, ⟨0, by decide⟩, by decide⟩
  · exact ⟨1, 0, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 1, 7, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 0, 8, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 2, 6, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 1, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 0, 1, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨1, 0, 7, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 2, 5, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 0, 0, by decide, by decide, by decide, ⟨0, by decide⟩, by decide⟩
  · exact ⟨1, 0, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨0, 1, 7, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 0, 8, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 5, 3, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 1, 0, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨1, 1, 6, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨2, 4, 2, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 5, 2, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨2, 5, 1, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 2, 25, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨0, 7, 1, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 7, 19, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨0, 2, 6, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 2, 24, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨1, 7, 0, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨2, 1, 5, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 2, 5, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨2, 2, 4, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨0, 8, 19, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨0, 4, 4, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 4, 22, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨0, 8, 0, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨1, 8, 18, by decide, by decide, by decide, ⟨3, by decide⟩, by decide⟩
  · exact ⟨0, 0, 1, by decide, by decide, by decide, ⟨1, by decide⟩, by decide⟩
  · exact ⟨1, 0, 7, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩
  · exact ⟨4, 2, 2, by decide, by decide, by decide, ⟨2, by decide⟩, by decide⟩

private theorem powerOfThree (a r : ℕ) (ha : 0 < a) (hr : r < 3 ^ a) :
    ∃ x y z : ℕ, x < 3 ^ a ∧ y < 3 ^ a ∧ z < 3 ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 3 ^ a = r := by
  by_cases hsmall : a < 4
  · exact powerOfThreeSmall a r ha hsmall hr
  by_cases hlarge : 6 ≤ a
  · exact powerOfThreeLarge a r hlarge hr
  have ha45 : a = 4 ∨ a = 5 := by omega
  have hn : (3 : ℤ) ^ a = 81 ∨ (3 : ℤ) ^ a = 243 := by
    rcases ha45 with rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  obtain ⟨t, c, y, hx0, hxlt, hc0, hclt, hy0, hy3, hbase⟩ :=
    intermediateSeed (3 ^ a) (r : ℤ) hn
  exact boundedLift a r t c y (by omega) hr hx0 hxlt hc0 hclt hy0 hy3 hbase

private theorem cardUnitsCoprime (p a : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (ha : 0 < a) : (Nat.card (ZMod (p ^ a))ˣ).Coprime 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ hp]
  apply Nat.Coprime.mul_left
  · exact ((Nat.prime_three.coprime_iff_not_dvd).2 (by omega : ¬ 3 ∣ p)).symm.pow_left _
  · exact ((Nat.prime_three.coprime_iff_not_dvd).2
      (by have := hp.two_le; omega : ¬ 3 ∣ p - 1)).symm

private theorem cubeInjective (p : ℕ) (hp : p.Prime) (hmod : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : (Nat.card (ZMod p)ˣ).Coprime 3 := by
    have : NeZero p := ⟨hp.ne_zero⟩
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    exact ((Nat.prime_three.coprime_iff_not_dvd).2
      (by have := hp.two_le; omega : ¬ 3 ∣ p - 1)).symm
  intro x y hxy
  by_cases hx : x = 0
  · subst x
    exact (eq_zero_of_pow_eq_zero (by simpa using hxy.symm : y ^ 3 = 0)).symm
  by_cases hy : y = 0
  · subst y
    exact eq_zero_of_pow_eq_zero (by simpa using hxy : x ^ 3 = 0)
  have h := (powCoprime hcard).injective
    (a₁ := Units.mk0 x hx) (a₂ := Units.mk0 y hy) (Units.ext (by simpa using hxy))
  exact congrArg Units.val h

private theorem unitOfReduction (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (u : ZMod (p ^ a)) (h : ZMod.castHom (dvd_pow_self p ha.ne') (ZMod p) u ≠ 0) :
    IsUnit u := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val u] at h ⊢
  simpa only [map_natCast, ne_eq, ZMod.natCast_eq_zero_iff,
    ZMod.isUnit_natCast_iff_not_dvd_pow hp ha] using h

private theorem primePowerOneCube (p a : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (ha : 0 < a) (s r : ℕ) (hr : r < p ^ a) (hs : p ^ a ≤ s ^ 3)
    (hs' : s ^ 3 < 2 * p ^ a) (hsr : (s : ZMod p) ^ 9 ≠ (r : ZMod p)) :
    ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r := by
  let n := p ^ a
  have : NeZero n := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  let red : ZMod n →+* ZMod p := ZMod.castHom (dvd_pow_self p ha.ne') _
  have hn_p : (n : ZMod p) = 0 := by
    exact (ZMod.natCast_eq_zero_iff n p).mpr (dvd_pow_self p ha.ne')
  have h19 : IsUnit (-(19 : ZMod n)) := by
    apply unitOfReduction p a hp ha
    change red (-(19 : ZMod n)) ≠ 0
    rw [map_neg, neg_ne_zero, map_ofNat]
    change ((19 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have he := (Nat.dvd_prime (by decide : Nat.Prime 19)).1 hd
    rcases he with he | he <;> simp_all
  have htwo : 2 ≤ n := hp.two_le.trans (le_self_pow₀ hp.one_lt.le ha.ne')
  let x := s ^ 3 - n
  have hx_lt : x < n := by dsimp [x]; omega
  have hsum : x + n = s ^ 3 := Nat.sub_add_cancel hs
  have hxp : (x : ZMod p) = (s : ZMod p) ^ 3 := by
    have h := congrArg (fun k : ℕ => (k : ZMod p)) hsum
    simpa [hn_p] using h
  have hu : IsUnit ((r : ZMod n) - (x : ZMod n) ^ 3) := by
    apply unitOfReduction p a hp ha
    change red ((r : ZMod n) - (x : ZMod n) ^ 3) ≠ 0
    rw [map_sub, map_pow, map_natCast, map_natCast, hxp, ← pow_mul, sub_ne_zero]
    exact hsr.symm
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := h19
  obtain ⟨w, hw⟩ := (powCoprime (cardUnitsCoprime p a hp hmod ha)).surjective (v⁻¹ * u)
  have hw' : w ^ 3 = v⁻¹ * u := hw
  have he := congrArg Units.val (show v * w ^ 3 = u by rw [hw', ← mul_assoc, mul_inv_cancel, one_mul])
  change (v : ZMod n) * (w : ZMod n) ^ 3 = (u : ZMod n) at he
  rw [hv, hu] at he
  let y := (w : ZMod n).val
  have hy : (y : ZMod n) = w := ZMod.natCast_zmod_val _
  have hy_lt : y < n := ZMod.val_lt _
  have : Fact (1 < n) := ⟨by omega⟩
  have hy0 : 0 < y := by
    by_contra hh
    have hz : y = 0 := by omega
    exact w.ne_zero (by simpa [hz] using hy.symm)
  let z := n - y
  have hz_lt : z < n := by dsimp [z]; omega
  have hyz : y + z = n := by dsimp [z]; omega
  have hz : (z : ZMod n) = -(y : ZMod n) := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, Nat.add_comm z y, hyz, ZMod.natCast_self]
  refine ⟨x, y, z, hx_lt, hy_lt, hz_lt, ⟨s, by rwa [Nat.add_assoc, hyz]⟩, ?_⟩
  have hf : ((x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3 : ℕ) : ZMod n) = (r : ZMod n) := by
    push_cast
    rw [hz, hy]
    linear_combination he
  have hr' : r < n := hr
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt hr'] using congrArg ZMod.val hf

private theorem primePowerTwoCubes (p a : ℕ) (hp : p.Prime) (hmod : p % 3 = 2)
    (ha : 0 < a) (r : ℕ) (hr : r < p ^ a) (t : ℕ)
    (ht : p ^ a ≤ t ^ 3) (ht' : (t + 1) ^ 3 < 2 * p ^ a) :
    ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r := by
  have : Fact p.Prime := ⟨hp⟩
  have hmon : t ^ 3 ≤ (t + 1) ^ 3 := Nat.pow_le_pow_left (by omega) _
  by_cases htr : (t : ZMod p) ^ 9 = (r : ZMod p)
  · apply primePowerOneCube p a hp hmod ha (t + 1) r hr (ht.trans hmon) ht'
    intro h
    rw [← htr, Nat.cast_add, Nat.cast_one] at h
    have hc := cubeInjective p hp hmod
    have hh : (((t : ZMod p) + 1) ^ 3) ^ 3 = ((t : ZMod p) ^ 3) ^ 3 := by
      simpa only [← pow_mul] using h
    have hlin := hc (hc hh)
    exact one_ne_zero (add_left_cancel (hlin.trans (add_zero _).symm))
  · exact primePowerOneCube p a hp hmod ha t r hr ht (hmon.trans_lt ht') htr

private theorem coverSmallFromArray (p a r root : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hmod : p % 3 = 2) (hr : r < p ^ a)
    (hroot : root = 0 ∨ (p ^ a ≤ root ^ 3 ∧ root ^ 3 < 2 * p ^ a))
    (rows : Array (ℕ × ℕ × ℕ × ℕ))
    (hrows : ∀ i : Fin (p ^ a / (if root = 0 then 1 else p)),
      let (x, y, z, t) := rows[i.val]!
      let d := if root = 0 then 1 else p
      let e := if root = 0 then 0 else root ^ 9 % p
      x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧ x + y + z = t ^ 3 ∧
      (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = e + d * i.val) :
    ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r := by
  let d := if root = 0 then 1 else p
  let e := if root = 0 then 0 else root ^ 9 % p
  by_cases hbad : r % d = e
  · have hd0 : 0 < d := by dsimp [d]; split <;> simp [hp.pos]
    have hdn : d ∣ p ^ a := by
      dsimp [d]
      split
      · exact one_dvd _
      · exact dvd_pow_self p ha.ne'
    have hi : r / d < p ^ a / d := by
      rw [Nat.div_lt_iff_lt_mul hd0, Nat.div_mul_cancel hdn]
      exact hr
    let i : Fin (p ^ a / d) := ⟨r / d, hi⟩
    have hrr : e + d * i.val = r := by
      simpa only [i, hbad] using Nat.mod_add_div r d
    have hcert := hrows i
    rcases hrow : rows[i.val]! with ⟨x, y, z, t⟩
    rw [hrow] at hcert
    obtain ⟨hx, hy, hz, hs, hc⟩ := hcert
    exact ⟨x, y, z, hx, hy, hz, ⟨t, hs⟩, hc.trans hrr⟩
  · have hne : root ≠ 0 := by
      intro hz
      exact hbad (by simp only [d, e, hz, if_true, Nat.mod_one])
    obtain ⟨hl, hu⟩ := hroot.resolve_left hne
    apply primePowerOneCube p a hp hmod ha root r hr hl hu
    intro he
    apply hbad
    have hh : ((root ^ 9 : ℕ) : ZMod p) = (r : ZMod p) := by simpa only [Nat.cast_pow] using he
    have hh' := (ZMod.natCast_eq_natCast_iff _ _ p).mp hh
    simpa only [d, e, if_neg hne, Nat.ModEq] using hh'.symm

set_option maxRecDepth 8192 in
private theorem classifySmall (p a : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hmod : p % 3 = 2) (hsize : p ^ a < 512) :
    (p, a) ∈ [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (5, 1),
      (5, 2), (5, 3), (11, 1), (11, 2), (17, 1), (17, 2), (23, 1), (29, 1), (41, 1),
      (47, 1), (53, 1), (59, 1), (71, 1), (83, 1), (89, 1), (101, 1), (107, 1), (113, 1),
      (131, 1), (137, 1), (149, 1), (167, 1), (173, 1), (179, 1), (191, 1), (197, 1), (227, 1),
      (233, 1), (239, 1), (251, 1), (257, 1), (263, 1), (269, 1), (281, 1), (293, 1), (311, 1),
      (317, 1), (347, 1), (353, 1), (359, 1), (383, 1), (389, 1), (401, 1), (419, 1), (431, 1),
      (443, 1), (449, 1), (461, 1), (467, 1), (479, 1), (491, 1), (503, 1), (509, 1)] := by
  have hple : p ≤ p ^ a := le_self_pow₀ hp.one_lt.le ha.ne'
  have hplt : p < 512 := hple.trans_lt hsize
  have halt : a < 9 := by
    by_contra h
    have hpow : (2 : ℕ) ^ 9 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (hpow.trans (Nat.pow_le_pow_left hp.two_le _))) hsize
  let i : Fin 512 := ⟨p, hplt⟩
  let j : Fin 9 := ⟨a, halt⟩
  have hfinite : ∀ i : Fin 512, i.val % 3 = 2 → i.val.Prime → ∀ j : Fin 9,
      0 < j.val → i.val ^ j.val < 512 →
      (i.val, j.val) ∈ [(2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (5, 1),
      (5, 2), (5, 3), (11, 1), (11, 2), (17, 1), (17, 2), (23, 1), (29, 1), (41, 1),
      (47, 1), (53, 1), (59, 1), (71, 1), (83, 1), (89, 1), (101, 1), (107, 1), (113, 1),
      (131, 1), (137, 1), (149, 1), (167, 1), (173, 1), (179, 1), (191, 1), (197, 1), (227, 1),
      (233, 1), (239, 1), (251, 1), (257, 1), (263, 1), (269, 1), (281, 1), (293, 1), (311, 1),
      (317, 1), (347, 1), (353, 1), (359, 1), (383, 1), (389, 1), (401, 1), (419, 1), (431, 1),
      (443, 1), (449, 1), (461, 1), (467, 1), (479, 1), (491, 1), (503, 1), (509, 1)] := by decide +kernel
  exact hfinite i hmod hp j ha hsize

private theorem smallCase2 (r : ℕ) (hr : r < 2 ^ 1) :
    ∃ x y z : ℕ, x < 2 ^ 1 ∧ y < 2 ^ 1 ∧ z < 2 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 1 = r := by
  exact coverSmallFromArray 2 1 r 0 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (0, 1, 0, 1)] (by decide +kernel)

private theorem smallCase4 (r : ℕ) (hr : r < 2 ^ 2) :
    ∃ x y z : ℕ, x < 2 ^ 2 ∧ y < 2 ^ 2 ∧ z < 2 ^ 2 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 2 = r := by
  exact coverSmallFromArray 2 2 r 0 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (0, 1, 0, 1), (3, 3, 2, 2), (2, 3, 3, 2)] (by decide +kernel)

private theorem smallCase8 (r : ℕ) (hr : r < 2 ^ 3) :
    ∃ x y z : ℕ, x < 2 ^ 3 ∧ y < 2 ^ 3 ∧ z < 2 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 3 = r := by
  exact coverSmallFromArray 2 3 r 2 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (1, 5, 2, 2), (1, 7, 0, 2), (1, 1, 6, 2)] (by decide +kernel)

private theorem smallCase16 (r : ℕ) (hr : r < 2 ^ 4) :
    ∃ x y z : ℕ, x < 2 ^ 4 ∧ y < 2 ^ 4 ∧ z < 2 ^ 4 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 4 = r := by
  exact coverSmallFromArray 2 4 r 3 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 0, 0, 1), (3, 0, 5, 2), (0, 1, 0, 1), (2, 3, 3, 2), (0, 5, 3, 2), (0, 7, 1, 2),
      (0, 1, 7, 2), (0, 3, 5, 2)] (by decide +kernel)

private theorem smallCase32 (r : ℕ) (hr : r < 2 ^ 5) :
    ∃ x y z : ℕ, x < 2 ^ 5 ∧ y < 2 ^ 5 ∧ z < 2 ^ 5 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 5 = r := by
  exact coverSmallFromArray 2 5 r 0 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (1, 0, 0, 1), (3, 3, 2, 2), (0, 23, 4, 3), (5, 3, 0, 2), (0, 1, 0, 1),
      (1, 1, 6, 2), (0, 3, 24, 3), (0, 2, 6, 2), (1, 0, 7, 2), (1, 5, 21, 3), (0, 7, 1, 2),
      (3, 5, 0, 2), (0, 1, 7, 2), (1, 17, 9, 3), (7, 0, 1, 2), (2, 2, 4, 2), (1, 6, 1, 2),
      (1, 5, 2, 2), (3, 0, 5, 2), (1, 7, 0, 2), (6, 1, 1, 2), (1, 9, 17, 3), (2, 3, 3, 2),
      (0, 0, 1, 1), (0, 5, 3, 2), (1, 21, 5, 3), (2, 7, 18, 3), (7, 1, 0, 2), (5, 2, 1, 2),
      (1, 1, 25, 3), (0, 3, 5, 2)] (by decide +kernel)

private theorem smallCase64 (r : ℕ) (hr : r < 2 ^ 6) :
    ∃ x y z : ℕ, x < 2 ^ 6 ∧ y < 2 ^ 6 ∧ z < 2 ^ 6 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 6 = r := by
  exact primePowerTwoCubes 2 6 (by decide) (by decide) (by decide) r hr 4
    (by decide) (by decide)

private theorem smallCase128 (r : ℕ) (hr : r < 2 ^ 7) :
    ∃ x y z : ℕ, x < 2 ^ 7 ∧ y < 2 ^ 7 ∧ z < 2 ^ 7 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 7 = r := by
  exact coverSmallFromArray 2 7 r 6 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (7, 7, 13, 3), (5, 3, 0, 2), (5, 5, 17, 3), (1, 3, 4, 2), (13, 9, 5, 3),
      (3, 5, 0, 2), (15, 3, 9, 3), (0, 14, 13, 3), (3, 11, 13, 3), (3, 5, 19, 3), (13, 13, 1, 3),
      (0, 0, 1, 1), (1, 21, 5, 3), (13, 11, 3, 3), (5, 21, 38, 4), (3, 1, 4, 2), (1, 21, 42, 4),
      (11, 13, 3, 3), (23, 3, 1, 3), (4, 2, 2, 2), (1, 5, 21, 3), (1, 23, 3, 3), (7, 11, 9, 3),
      (2, 2, 4, 2), (1, 5, 2, 2), (1, 7, 0, 2), (11, 15, 1, 3), (3, 17, 7, 3), (5, 1, 21, 3),
      (1, 7, 19, 3), (5, 13, 9, 3), (0, 4, 4, 2), (5, 1, 2, 2), (5, 11, 11, 3), (1, 1, 6, 2),
      (2, 0, 6, 2), (3, 19, 5, 3), (3, 13, 11, 3), (1, 17, 9, 3), (4, 22, 1, 3), (3, 19, 42, 4),
      (7, 17, 3, 3), (1, 9, 17, 3), (2, 2, 23, 3), (3, 3, 21, 3), (7, 1, 0, 2), (1, 1, 25, 3),
      (0, 26, 1, 3), (3, 3, 2, 2), (7, 1, 19, 3), (3, 7, 17, 3), (0, 2, 6, 2), (11, 11, 5, 3),
      (11, 5, 11, 3), (9, 9, 9, 3), (0, 6, 21, 3), (7, 31, 26, 4), (15, 9, 3, 3), (5, 21, 1, 3),
      (0, 6, 2, 2), (7, 15, 5, 3), (5, 19, 3, 3), (1, 9, 54, 4)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase256 (r : ℕ) (hr : r < 2 ^ 8) :
    ∃ x y z : ℕ, x < 2 ^ 8 ∧ y < 2 ^ 8 ∧ z < 2 ^ 8 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 2 ^ 8 = r := by
  exact coverSmallFromArray 2 8 r 7 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 0, 0, 1), (6, 15, 6, 3), (0, 1, 0, 1), (0, 59, 5, 4), (22, 5, 0, 3), (19, 4, 4, 3),
      (2, 1, 24, 3), (2, 11, 51, 4), (9, 6, 12, 3), (3, 6, 18, 3), (5, 14, 8, 3), (2, 3, 3, 2),
      (10, 29, 25, 4), (3, 0, 24, 3), (13, 10, 4, 3), (6, 3, 18, 3), (0, 21, 6, 3), (4, 15, 45, 4),
      (10, 9, 8, 3), (10, 11, 6, 3), (1, 0, 7, 2), (4, 15, 8, 3), (0, 1, 7, 2), (7, 14, 6, 3),
      (25, 2, 0, 3), (11, 0, 16, 3), (2, 25, 0, 3), (4, 19, 4, 3), (1, 6, 20, 3), (18, 7, 2, 3),
      (12, 9, 6, 3), (0, 3, 5, 2), (1, 42, 21, 4), (3, 18, 6, 3), (2, 9, 16, 3), (2, 11, 14, 3),
      (1, 26, 0, 3), (3, 50, 11, 4), (5, 30, 29, 4), (7, 20, 37, 4), (1, 6, 1, 2), (3, 8, 53, 4),
      (21, 2, 4, 3), (7, 0, 20, 3), (9, 4, 14, 3), (3, 4, 20, 3), (0, 17, 47, 4), (15, 42, 7, 4),
      (9, 10, 8, 3), (0, 47, 17, 4), (5, 18, 4, 3), (7, 18, 39, 4), (12, 13, 2, 3), (2, 23, 2, 3),
      (21, 0, 6, 3), (7, 0, 1, 2), (4, 5, 18, 3), (3, 4, 1, 2), (4, 17, 6, 3), (14, 11, 2, 3),
      (2, 5, 20, 3), (2, 7, 18, 3), (5, 4, 18, 3), (4, 35, 25, 4), (1, 4, 22, 3), (3, 2, 22, 3),
      (4, 1, 22, 3), (0, 3, 24, 3), (1, 10, 16, 3), (11, 14, 2, 3), (4, 1, 59, 4), (6, 19, 2, 3),
      (2, 5, 1, 2), (10, 15, 2, 3), (13, 4, 10, 3), (6, 11, 10, 3), (1, 14, 12, 3), (11, 2, 14, 3),
      (22, 1, 4, 3), (7, 10, 10, 3), (14, 13, 0, 3), (0, 23, 4, 3), (5, 2, 20, 3), (15, 6, 6, 3),
      (0, 21, 43, 4), (12, 15, 0, 3), (26, 1, 0, 3), (10, 3, 14, 3), (0, 5, 22, 3), (0, 7, 20, 3),
      (0, 17, 10, 3), (2, 35, 27, 4), (6, 21, 0, 3), (3, 54, 7, 4), (5, 2, 1, 2), (12, 11, 4, 3),
      (1, 0, 26, 3), (19, 6, 2, 3), (2, 1, 5, 2), (4, 3, 20, 3), (1, 4, 3, 2), (0, 7, 1, 2),
      (4, 1, 3, 2), (2, 3, 22, 3), (10, 13, 4, 3), (3, 0, 5, 2), (13, 0, 14, 3), (2, 3, 59, 4),
      (9, 12, 6, 3), (3, 12, 12, 3), (6, 1, 20, 3), (4, 3, 1, 2), (1, 2, 5, 2), (3, 10, 14, 3),
      (0, 9, 55, 4), (6, 35, 23, 4), (1, 18, 8, 3), (0, 15, 12, 3), (0, 25, 2, 3), (15, 12, 0, 3),
      (2, 13, 12, 3), (4, 7, 16, 3), (6, 1, 1, 2), (0, 19, 8, 3), (0, 5, 3, 2), (11, 10, 6, 3),
      (0, 9, 18, 3), (0, 11, 16, 3)] (by decide +kernel)

private theorem smallCase5 (r : ℕ) (hr : r < 5 ^ 1) :
    ∃ x y z : ℕ, x < 5 ^ 1 ∧ y < 5 ^ 1 ∧ z < 5 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 5 ^ 1 = r := by
  exact coverSmallFromArray 5 1 r 2 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 3, 4, 2)] (by decide +kernel)

private theorem smallCase25 (r : ℕ) (hr : r < 5 ^ 2) :
    ∃ x y z : ℕ, x < 5 ^ 2 ∧ y < 5 ^ 2 ∧ z < 5 ^ 2 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 5 ^ 2 = r := by
  exact coverSmallFromArray 5 2 r 3 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 4, 23, 3), (1, 0, 7, 2), (0, 0, 8, 2), (1, 5, 2, 2), (0, 5, 3, 2)] (by decide +kernel)

private theorem smallCase125 (r : ℕ) (hr : r < 5 ^ 3) :
    ∃ x y z : ℕ, x < 5 ^ 3 ∧ y < 5 ^ 3 ∧ z < 5 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 5 ^ 3 = r := by
  exact primePowerTwoCubes 5 3 (by decide) (by decide) (by decide) r hr 5
    (by decide) (by decide)

private theorem smallCase11 (r : ℕ) (hr : r < 11 ^ 1) :
    ∃ x y z : ℕ, x < 11 ^ 1 ∧ y < 11 ^ 1 ∧ z < 11 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 11 ^ 1 = r := by
  exact coverSmallFromArray 11 1 r 0 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (1, 0, 0, 1), (0, 0, 1, 1), (2, 4, 2, 2), (1, 5, 2, 2), (0, 1, 0, 1),
      (3, 1, 4, 2), (0, 6, 2, 2), (0, 4, 4, 2), (0, 1, 7, 2), (0, 2, 6, 2)] (by decide +kernel)

private theorem smallCase121 (r : ℕ) (hr : r < 11 ^ 2) :
    ∃ x y z : ℕ, x < 11 ^ 2 ∧ y < 11 ^ 2 ∧ z < 11 ^ 2 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 11 ^ 2 = r := by
  exact primePowerTwoCubes 11 2 (by decide) (by decide) (by decide) r hr 5
    (by decide) (by decide)

private theorem smallCase17 (r : ℕ) (hr : r < 17 ^ 1) :
    ∃ x y z : ℕ, x < 17 ^ 1 ∧ y < 17 ^ 1 ∧ z < 17 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 17 ^ 1 = r := by
  exact coverSmallFromArray 17 1 r 3 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 8, 2)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase289 (r : ℕ) (hr : r < 17 ^ 2) :
    ∃ x y z : ℕ, x < 17 ^ 2 ∧ y < 17 ^ 2 ∧ z < 17 ^ 2 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 17 ^ 2 = r := by
  exact primePowerTwoCubes 17 2 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

private theorem smallCase23 (r : ℕ) (hr : r < 23 ^ 1) :
    ∃ x y z : ℕ, x < 23 ^ 1 ∧ y < 23 ^ 1 ∧ z < 23 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 23 ^ 1 = r := by
  exact coverSmallFromArray 23 1 r 3 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 17, 9, 3)] (by decide +kernel)

private theorem smallCase29 (r : ℕ) (hr : r < 29 ^ 1) :
    ∃ x y z : ℕ, x < 29 ^ 1 ∧ y < 29 ^ 1 ∧ z < 29 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 29 ^ 1 = r := by
  exact coverSmallFromArray 29 1 r 0 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 0, 0), (1, 0, 0, 1), (3, 1, 4, 2), (0, 3, 5, 2), (0, 2, 6, 2), (0, 1, 0, 1),
      (1, 5, 2, 2), (4, 4, 0, 2), (0, 8, 0, 2), (0, 14, 13, 3), (0, 10, 17, 3), (3, 0, 5, 2),
      (1, 4, 3, 2), (6, 1, 1, 2), (3, 5, 0, 2), (2, 6, 0, 2), (2, 24, 1, 3), (0, 25, 2, 3),
      (2, 2, 4, 2), (1, 3, 4, 2), (4, 3, 1, 2), (0, 0, 8, 2), (2, 9, 16, 3), (3, 4, 1, 2),
      (0, 0, 1, 1), (0, 6, 2, 2), (0, 5, 3, 2), (2, 4, 2, 2), (0, 7, 1, 2)] (by decide +kernel)

private theorem smallCase41 (r : ℕ) (hr : r < 41 ^ 1) :
    ∃ x y z : ℕ, x < 41 ^ 1 ∧ y < 41 ^ 1 ∧ z < 41 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 41 ^ 1 = r := by
  exact coverSmallFromArray 41 1 r 4 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 0, 27, 3)] (by decide +kernel)

private theorem smallCase47 (r : ℕ) (hr : r < 47 ^ 1) :
    ∃ x y z : ℕ, x < 47 ^ 1 ∧ y < 47 ^ 1 ∧ z < 47 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 47 ^ 1 = r := by
  exact coverSmallFromArray 47 1 r 4 (by decide) (by decide) (by decide) hr (by decide)
    #[(3, 3, 2, 2)] (by decide +kernel)

private theorem smallCase53 (r : ℕ) (hr : r < 53 ^ 1) :
    ∃ x y z : ℕ, x < 53 ^ 1 ∧ y < 53 ^ 1 ∧ z < 53 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 53 ^ 1 = r := by
  exact coverSmallFromArray 53 1 r 4 (by decide) (by decide) (by decide) hr (by decide)
    #[(3, 0, 5, 2)] (by decide +kernel)

private theorem smallCase59 (r : ℕ) (hr : r < 59 ^ 1) :
    ∃ x y z : ℕ, x < 59 ^ 1 ∧ y < 59 ^ 1 ∧ z < 59 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 59 ^ 1 = r := by
  exact coverSmallFromArray 59 1 r 4 (by decide) (by decide) (by decide) hr (by decide)
    #[(3, 2, 3, 2)] (by decide +kernel)

private theorem smallCase71 (r : ℕ) (hr : r < 71 ^ 1) :
    ∃ x y z : ℕ, x < 71 ^ 1 ∧ y < 71 ^ 1 ∧ z < 71 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 71 ^ 1 = r := by
  exact coverSmallFromArray 71 1 r 5 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 3, 24, 3)] (by decide +kernel)

private theorem smallCase83 (r : ℕ) (hr : r < 83 ^ 1) :
    ∃ x y z : ℕ, x < 83 ^ 1 ∧ y < 83 ^ 1 ∧ z < 83 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 83 ^ 1 = r := by
  exact coverSmallFromArray 83 1 r 5 (by decide) (by decide) (by decide) hr (by decide)
    #[(4, 4, 0, 2)] (by decide +kernel)

private theorem smallCase89 (r : ℕ) (hr : r < 89 ^ 1) :
    ∃ x y z : ℕ, x < 89 ^ 1 ∧ y < 89 ^ 1 ∧ z < 89 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 89 ^ 1 = r := by
  exact coverSmallFromArray 89 1 r 5 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 3, 5, 2)] (by decide +kernel)

private theorem smallCase101 (r : ℕ) (hr : r < 101 ^ 1) :
    ∃ x y z : ℕ, x < 101 ^ 1 ∧ y < 101 ^ 1 ∧ z < 101 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 101 ^ 1 = r := by
  exact coverSmallFromArray 101 1 r 5 (by decide) (by decide) (by decide) hr (by decide)
    #[(5, 2, 1, 2)] (by decide +kernel)

private theorem smallCase107 (r : ℕ) (hr : r < 107 ^ 1) :
    ∃ x y z : ℕ, x < 107 ^ 1 ∧ y < 107 ^ 1 ∧ z < 107 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 107 ^ 1 = r := by
  exact coverSmallFromArray 107 1 r 5 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 1, 6, 2)] (by decide +kernel)

private theorem smallCase113 (r : ℕ) (hr : r < 113 ^ 1) :
    ∃ x y z : ℕ, x < 113 ^ 1 ∧ y < 113 ^ 1 ∧ z < 113 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 113 ^ 1 = r := by
  exact primePowerTwoCubes 113 1 (by decide) (by decide) (by decide) r hr 5
    (by decide) (by decide)

private theorem smallCase131 (r : ℕ) (hr : r < 131 ^ 1) :
    ∃ x y z : ℕ, x < 131 ^ 1 ∧ y < 131 ^ 1 ∧ z < 131 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 131 ^ 1 = r := by
  exact coverSmallFromArray 131 1 r 6 (by decide) (by decide) (by decide) hr (by decide)
    #[(3, 5, 0, 2)] (by decide +kernel)

private theorem smallCase137 (r : ℕ) (hr : r < 137 ^ 1) :
    ∃ x y z : ℕ, x < 137 ^ 1 ∧ y < 137 ^ 1 ∧ z < 137 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 137 ^ 1 = r := by
  exact coverSmallFromArray 137 1 r 6 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 11, 15, 3)] (by decide +kernel)

private theorem smallCase149 (r : ℕ) (hr : r < 149 ^ 1) :
    ∃ x y z : ℕ, x < 149 ^ 1 ∧ y < 149 ^ 1 ∧ z < 149 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 149 ^ 1 = r := by
  exact coverSmallFromArray 149 1 r 6 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 5, 3, 2)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase167 (r : ℕ) (hr : r < 167 ^ 1) :
    ∃ x y z : ℕ, x < 167 ^ 1 ∧ y < 167 ^ 1 ∧ z < 167 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 167 ^ 1 = r := by
  exact coverSmallFromArray 167 1 r 6 (by decide) (by decide) (by decide) hr (by decide)
    #[(2, 2, 4, 2)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase173 (r : ℕ) (hr : r < 173 ^ 1) :
    ∃ x y z : ℕ, x < 173 ^ 1 ∧ y < 173 ^ 1 ∧ z < 173 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 173 ^ 1 = r := by
  exact primePowerTwoCubes 173 1 (by decide) (by decide) (by decide) r hr 6
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase179 (r : ℕ) (hr : r < 179 ^ 1) :
    ∃ x y z : ℕ, x < 179 ^ 1 ∧ y < 179 ^ 1 ∧ z < 179 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 179 ^ 1 = r := by
  exact primePowerTwoCubes 179 1 (by decide) (by decide) (by decide) r hr 6
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase191 (r : ℕ) (hr : r < 191 ^ 1) :
    ∃ x y z : ℕ, x < 191 ^ 1 ∧ y < 191 ^ 1 ∧ z < 191 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 191 ^ 1 = r := by
  exact primePowerTwoCubes 191 1 (by decide) (by decide) (by decide) r hr 6
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase197 (r : ℕ) (hr : r < 197 ^ 1) :
    ∃ x y z : ℕ, x < 197 ^ 1 ∧ y < 197 ^ 1 ∧ z < 197 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 197 ^ 1 = r := by
  exact primePowerTwoCubes 197 1 (by decide) (by decide) (by decide) r hr 6
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase227 (r : ℕ) (hr : r < 227 ^ 1) :
    ∃ x y z : ℕ, x < 227 ^ 1 ∧ y < 227 ^ 1 ∧ z < 227 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 227 ^ 1 = r := by
  exact coverSmallFromArray 227 1 r 7 (by decide) (by decide) (by decide) hr (by decide)
    #[(1, 4, 22, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase233 (r : ℕ) (hr : r < 233 ^ 1) :
    ∃ x y z : ℕ, x < 233 ^ 1 ∧ y < 233 ^ 1 ∧ z < 233 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 233 ^ 1 = r := by
  exact coverSmallFromArray 233 1 r 7 (by decide) (by decide) (by decide) hr (by decide)
    #[(7, 18, 2, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase239 (r : ℕ) (hr : r < 239 ^ 1) :
    ∃ x y z : ℕ, x < 239 ^ 1 ∧ y < 239 ^ 1 ∧ z < 239 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 239 ^ 1 = r := by
  exact coverSmallFromArray 239 1 r 7 (by decide) (by decide) (by decide) hr (by decide)
    #[(4, 1, 22, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase251 (r : ℕ) (hr : r < 251 ^ 1) :
    ∃ x y z : ℕ, x < 251 ^ 1 ∧ y < 251 ^ 1 ∧ z < 251 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 251 ^ 1 = r := by
  exact coverSmallFromArray 251 1 r 7 (by decide) (by decide) (by decide) hr (by decide)
    #[(6, 21, 0, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase257 (r : ℕ) (hr : r < 257 ^ 1) :
    ∃ x y z : ℕ, x < 257 ^ 1 ∧ y < 257 ^ 1 ∧ z < 257 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 257 ^ 1 = r := by
  exact primePowerTwoCubes 257 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase263 (r : ℕ) (hr : r < 263 ^ 1) :
    ∃ x y z : ℕ, x < 263 ^ 1 ∧ y < 263 ^ 1 ∧ z < 263 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 263 ^ 1 = r := by
  exact primePowerTwoCubes 263 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase269 (r : ℕ) (hr : r < 269 ^ 1) :
    ∃ x y z : ℕ, x < 269 ^ 1 ∧ y < 269 ^ 1 ∧ z < 269 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 269 ^ 1 = r := by
  exact primePowerTwoCubes 269 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase281 (r : ℕ) (hr : r < 281 ^ 1) :
    ∃ x y z : ℕ, x < 281 ^ 1 ∧ y < 281 ^ 1 ∧ z < 281 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 281 ^ 1 = r := by
  exact primePowerTwoCubes 281 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase293 (r : ℕ) (hr : r < 293 ^ 1) :
    ∃ x y z : ℕ, x < 293 ^ 1 ∧ y < 293 ^ 1 ∧ z < 293 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 293 ^ 1 = r := by
  exact primePowerTwoCubes 293 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase311 (r : ℕ) (hr : r < 311 ^ 1) :
    ∃ x y z : ℕ, x < 311 ^ 1 ∧ y < 311 ^ 1 ∧ z < 311 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 311 ^ 1 = r := by
  exact primePowerTwoCubes 311 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase317 (r : ℕ) (hr : r < 317 ^ 1) :
    ∃ x y z : ℕ, x < 317 ^ 1 ∧ y < 317 ^ 1 ∧ z < 317 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 317 ^ 1 = r := by
  exact primePowerTwoCubes 317 1 (by decide) (by decide) (by decide) r hr 7
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase347 (r : ℕ) (hr : r < 347 ^ 1) :
    ∃ x y z : ℕ, x < 347 ^ 1 ∧ y < 347 ^ 1 ∧ z < 347 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 347 ^ 1 = r := by
  exact coverSmallFromArray 347 1 r 8 (by decide) (by decide) (by decide) hr (by decide)
    #[(16, 3, 8, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase353 (r : ℕ) (hr : r < 353 ^ 1) :
    ∃ x y z : ℕ, x < 353 ^ 1 ∧ y < 353 ^ 1 ∧ z < 353 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 353 ^ 1 = r := by
  exact coverSmallFromArray 353 1 r 8 (by decide) (by decide) (by decide) hr (by decide)
    #[(0, 10, 17, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase359 (r : ℕ) (hr : r < 359 ^ 1) :
    ∃ x y z : ℕ, x < 359 ^ 1 ∧ y < 359 ^ 1 ∧ z < 359 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 359 ^ 1 = r := by
  exact coverSmallFromArray 359 1 r 8 (by decide) (by decide) (by decide) hr (by decide)
    #[(8, 8, 11, 3)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem smallCase383 (r : ℕ) (hr : r < 383 ^ 1) :
    ∃ x y z : ℕ, x < 383 ^ 1 ∧ y < 383 ^ 1 ∧ z < 383 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 383 ^ 1 = r := by
  exact primePowerTwoCubes 383 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase389 (r : ℕ) (hr : r < 389 ^ 1) :
    ∃ x y z : ℕ, x < 389 ^ 1 ∧ y < 389 ^ 1 ∧ z < 389 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 389 ^ 1 = r := by
  exact primePowerTwoCubes 389 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase401 (r : ℕ) (hr : r < 401 ^ 1) :
    ∃ x y z : ℕ, x < 401 ^ 1 ∧ y < 401 ^ 1 ∧ z < 401 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 401 ^ 1 = r := by
  exact primePowerTwoCubes 401 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase419 (r : ℕ) (hr : r < 419 ^ 1) :
    ∃ x y z : ℕ, x < 419 ^ 1 ∧ y < 419 ^ 1 ∧ z < 419 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 419 ^ 1 = r := by
  exact primePowerTwoCubes 419 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase431 (r : ℕ) (hr : r < 431 ^ 1) :
    ∃ x y z : ℕ, x < 431 ^ 1 ∧ y < 431 ^ 1 ∧ z < 431 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 431 ^ 1 = r := by
  exact primePowerTwoCubes 431 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase443 (r : ℕ) (hr : r < 443 ^ 1) :
    ∃ x y z : ℕ, x < 443 ^ 1 ∧ y < 443 ^ 1 ∧ z < 443 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 443 ^ 1 = r := by
  exact primePowerTwoCubes 443 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase449 (r : ℕ) (hr : r < 449 ^ 1) :
    ∃ x y z : ℕ, x < 449 ^ 1 ∧ y < 449 ^ 1 ∧ z < 449 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 449 ^ 1 = r := by
  exact primePowerTwoCubes 449 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase461 (r : ℕ) (hr : r < 461 ^ 1) :
    ∃ x y z : ℕ, x < 461 ^ 1 ∧ y < 461 ^ 1 ∧ z < 461 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 461 ^ 1 = r := by
  exact primePowerTwoCubes 461 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase467 (r : ℕ) (hr : r < 467 ^ 1) :
    ∃ x y z : ℕ, x < 467 ^ 1 ∧ y < 467 ^ 1 ∧ z < 467 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 467 ^ 1 = r := by
  exact primePowerTwoCubes 467 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase479 (r : ℕ) (hr : r < 479 ^ 1) :
    ∃ x y z : ℕ, x < 479 ^ 1 ∧ y < 479 ^ 1 ∧ z < 479 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 479 ^ 1 = r := by
  exact primePowerTwoCubes 479 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase491 (r : ℕ) (hr : r < 491 ^ 1) :
    ∃ x y z : ℕ, x < 491 ^ 1 ∧ y < 491 ^ 1 ∧ z < 491 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 491 ^ 1 = r := by
  exact primePowerTwoCubes 491 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase503 (r : ℕ) (hr : r < 503 ^ 1) :
    ∃ x y z : ℕ, x < 503 ^ 1 ∧ y < 503 ^ 1 ∧ z < 503 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 503 ^ 1 = r := by
  exact primePowerTwoCubes 503 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

set_option maxRecDepth 4096 in
private theorem smallCase509 (r : ℕ) (hr : r < 509 ^ 1) :
    ∃ x y z : ℕ, x < 509 ^ 1 ∧ y < 509 ^ 1 ∧ z < 509 ^ 1 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 509 ^ 1 = r := by
  exact primePowerTwoCubes 509 1 (by decide) (by decide) (by decide) r hr 8
    (by decide) (by decide)

/-- Coverage at the sixty-two small prime powers for primes congruent to two modulo three. -/
private theorem primePowersTwoSmall (p a r : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hmod : p % 3 = 2) (hsize : p ^ a < 512) (hr : r < p ^ a) :
    ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r := by
  have h := classifySmall p a hp ha hmod hsize
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact smallCase2 r hr
  · exact smallCase4 r hr
  · exact smallCase8 r hr
  · exact smallCase16 r hr
  · exact smallCase32 r hr
  · exact smallCase64 r hr
  · exact smallCase128 r hr
  · exact smallCase256 r hr
  · exact smallCase5 r hr
  · exact smallCase25 r hr
  · exact smallCase125 r hr
  · exact smallCase11 r hr
  · exact smallCase121 r hr
  · exact smallCase17 r hr
  · exact smallCase289 r hr
  · exact smallCase23 r hr
  · exact smallCase29 r hr
  · exact smallCase41 r hr
  · exact smallCase47 r hr
  · exact smallCase53 r hr
  · exact smallCase59 r hr
  · exact smallCase71 r hr
  · exact smallCase83 r hr
  · exact smallCase89 r hr
  · exact smallCase101 r hr
  · exact smallCase107 r hr
  · exact smallCase113 r hr
  · exact smallCase131 r hr
  · exact smallCase137 r hr
  · exact smallCase149 r hr
  · exact smallCase167 r hr
  · exact smallCase173 r hr
  · exact smallCase179 r hr
  · exact smallCase191 r hr
  · exact smallCase197 r hr
  · exact smallCase227 r hr
  · exact smallCase233 r hr
  · exact smallCase239 r hr
  · exact smallCase251 r hr
  · exact smallCase257 r hr
  · exact smallCase263 r hr
  · exact smallCase269 r hr
  · exact smallCase281 r hr
  · exact smallCase293 r hr
  · exact smallCase311 r hr
  · exact smallCase317 r hr
  · exact smallCase347 r hr
  · exact smallCase353 r hr
  · exact smallCase359 r hr
  · exact smallCase383 r hr
  · exact smallCase389 r hr
  · exact smallCase401 r hr
  · exact smallCase419 r hr
  · exact smallCase431 r hr
  · exact smallCase443 r hr
  · exact smallCase449 r hr
  · exact smallCase461 r hr
  · exact smallCase467 r hr
  · exact smallCase479 r hr
  · exact smallCase491 r hr
  · exact smallCase503 r hr
  · exact smallCase509 r hr

private theorem liftSmoothDigit (p : ℕ) (hp : p.Prime) (x c r y m : ℤ)
    (hm : 0 < m) (hpm : (p : ℤ) ∣ m) (hy0 : 0 ≤ y) (hylt : y < m)
    (hslope : ¬ (p : ℤ) ∣ 3 * (5 * y ^ 2 - 24 * (c - y) ^ 2))
    (h : x ^ 3 + 5 * y ^ 3 + 24 * (c - y) ^ 3 ≡ r [ZMOD m]) :
    ∃ v : ℤ, 0 ≤ v ∧ v < p * m ∧ (y ≡ v [ZMOD p]) ∧
      (x ^ 3 + 5 * v ^ 3 + 24 * (c - v) ^ 3 ≡ r [ZMOD (p : ℤ) * m]) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let f := fun w : ℤ => x ^ 3 + 5 * w ^ 3 + 24 * (c - w) ^ 3
  let slope := 3 * (5 * y ^ 2 - 24 * (c - y) ^ 2)
  change f y ≡ r [ZMOD m] at h
  obtain ⟨q, hq⟩ := h.dvd
  obtain ⟨k, hk⟩ := hpm
  have hne : (slope : ZMod p) ≠ 0 := by
    exact fun he => hslope ((ZMod.intCast_zmod_eq_zero_iff_dvd slope p).mp he)
  let d₀ : ZMod p := (q : ZMod p) / (slope : ZMod p)
  let d : ℤ := d₀.val
  have hd0 : 0 ≤ d := Int.natCast_nonneg _
  have hdlt : d < p := by dsimp [d]; exact_mod_cast (ZMod.val_lt d₀)
  have hdcast : (d : ZMod p) = d₀ := by
    simp only [d, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdigit : (p : ℤ) ∣ q - slope * d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hdcast]
    dsimp [d₀]
    field_simp
    ring
  obtain ⟨l, hl⟩ := hdigit
  let v := y + d * m
  have hv0 : 0 ≤ v := add_nonneg hy0 (mul_nonneg hd0 hm.le)
  have hvlt : v < p * m := by
    have hd_le : d ≤ (p : ℤ) - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_right hd_le hm.le
    rw [sub_mul, one_mul] at hmul
    dsimp [v]
    omega
  have hvmod : y ≡ v [ZMOD p] := by
    apply Int.modEq_of_dvd
    refine ⟨d * k, ?_⟩
    dsimp [v]
    rw [hk]
    ring
  have hshift : f v ≡ f y + slope * d * m [ZMOD (p : ℤ) * m] := by
    apply Int.modEq_of_dvd
    refine ⟨-(3 * d ^ 2 * k * (5 * y + 24 * (c - y)) - 19 * d ^ 3 * m * k), ?_⟩
    calc
      f y + slope * d * m - f v =
          -(m * m * (3 * d ^ 2 * (5 * y + 24 * (c - y)) - 19 * d ^ 3 * m)) := by
        dsimp [f, slope, v]
        ring
      _ = _ := by rw [hk]; ring
  have hfinish : f y + slope * d * m ≡ r [ZMOD (p : ℤ) * m] := by
    apply Int.modEq_of_dvd
    refine ⟨l, ?_⟩
    calc
      r - (f y + slope * d * m) = (r - f y) - slope * d * m := by ring
      _ = m * (q - slope * d) := by rw [hq]; ring
      _ = _ := by rw [hl]; ring
  exact ⟨v, hv0, hvlt, hvmod, hshift.trans hfinish⟩

/-- Lift a nonsingular point on the line with fixed first coordinate and fixed sum of the other two. -/
private theorem liftSmoothCubeLine (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (x c r seed : ℤ)
    (hy0 : 0 ≤ seed) (hylt : seed < p)
    (hslope : ¬ (p : ℤ) ∣ 3 * (5 * seed ^ 2 - 24 * (c - seed) ^ 2))
    (h : x ^ 3 + 5 * seed ^ 3 + 24 * (c - seed) ^ 3 ≡ r [ZMOD p]) :
    ∃ v : ℤ, 0 ≤ v ∧ v < (p : ℤ) ^ a ∧ (seed ≡ v [ZMOD p]) ∧
      (x ^ 3 + 5 * v ^ 3 + 24 * (c - v) ^ 3 ≡ r [ZMOD (p : ℤ) ^ a]) := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases hz : a = 0
    · subst a
      simpa only [Nat.zero_add, pow_one] using ⟨seed, hy0, hylt, Int.ModEq.refl seed, h⟩
    obtain ⟨y, hy0', hylt', hymod, hy⟩ := ih (by omega)
    have hderiv := (((hymod.pow 2).mul_left 5).sub
      ((((Int.ModEq.refl c).sub hymod).pow 2).mul_left 24)).mul_left 3
    have hnonzero : ¬ (p : ℤ) ∣ 3 * (5 * y ^ 2 - 24 * (c - y) ^ 2) := by
      intro hzero
      exact hslope (Int.modEq_zero_iff_dvd.mp
        (hderiv.trans (Int.modEq_zero_iff_dvd.mpr hzero)))
    have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    obtain ⟨v, hv0, hvlt, hvmod, hvEq⟩ := liftSmoothDigit p hp x c r y ((p : ℤ) ^ a)
      (pow_pos hp0 _) (dvd_pow_self (p : ℤ) hz) hy0' hylt' hnonzero hy
    have hpow : (p : ℤ) ^ a.succ = (p : ℤ) * (p : ℤ) ^ a := by rw [pow_succ, mul_comm]
    exact ⟨v, hv0, hpow.symm ▸ hvlt, hymod.trans hvmod, hpow.symm ▸ hvEq⟩

/-- With the other two coordinates summing to the modulus minus one, every lift stays in bounds. -/
private theorem boundedSmoothCubeLine (p a r t x : ℕ) (hp : p.Prime) (ha : 0 < a)
    (hr : r < p ^ a) (hx : x < p ^ a) (hsum : x + (p ^ a - 1) = t ^ 3)
    (seed : ℤ) (hy0 : 0 ≤ seed) (hylt : seed < p)
    (hslope : ¬ (p : ℤ) ∣ 3 * (5 * seed ^ 2 - 24 * (((p ^ a - 1 : ℕ) : ℤ) - seed) ^ 2))
    (h : (x : ℤ) ^ 3 + 5 * seed ^ 3 + 24 * (((p ^ a - 1 : ℕ) : ℤ) - seed) ^ 3
      ≡ (r : ℤ) [ZMOD p]) :
    ∃ u v w : ℕ, u < p ^ a ∧ v < p ^ a ∧ w < p ^ a ∧
      (∃ t : ℕ, u + v + w = t ^ 3) ∧ (u ^ 3 + 5 * v ^ 3 + 24 * w ^ 3) % p ^ a = r := by
  let n : ℕ := p ^ a
  let c : ℕ := n - 1
  obtain ⟨y, hy, hylt', _, hyEq⟩ := liftSmoothCubeLine p a hp ha x c r seed hy0 hylt hslope h
  have hncast : ((p : ℤ) ^ a) = (n : ℤ) := by simp only [n, Nat.cast_pow]
  rw [hncast] at hylt' hyEq
  let v := y.toNat
  have hvcast : (v : ℤ) = y := Int.toNat_of_nonneg hy
  have hvlt : v < n := by
    have hv : (v : ℤ) < (n : ℤ) := hvcast.symm ▸ hylt'
    exact_mod_cast hv
  have hvc : v ≤ c := by dsimp [c]; omega
  let w := c - v
  have hwlt : w < n := by dsimp [w, c]; omega
  have hwcast : (w : ℤ) = (c : ℤ) - y := by
    dsimp [w]
    rw [Int.ofNat_sub hvc, hvcast]
  have hvw : v + w = c := by dsimp [w]; omega
  have hr' : (r : ℤ) < (n : ℤ) := by exact_mod_cast (show r < n from hr)
  refine ⟨x, v, w, hx, hvlt, hwlt, ⟨t, by rwa [Nat.add_assoc, hvw]⟩, ?_⟩
  change ((x : ℤ) ^ 3 + 5 * y ^ 3 + 24 * ((c : ℤ) - y) ^ 3) % n = (r : ℤ) % n at hyEq
  rw [Int.emod_eq_of_lt (by positivity) hr'] at hyEq
  apply Int.ofNat.inj
  change (((x ^ 3 + 5 * v ^ 3 + 24 * w ^ 3) % n : ℕ) : ℤ) = (r : ℤ)
  push_cast
  rwa [hvcast, hwcast]

private theorem coverFromSeedArray (p r : ℕ) (hp : p.Prime) (hr : r < p ^ 3)
    (rows : Array (ℕ × ℕ))
    (hrows : ∀ i : Fin p,
      let t := rows[i.val]!.1
      let y := rows[i.val]!.2
      let c := p ^ 3 - 1
      let x := t ^ 3 - c
      c ≤ t ^ 3 ∧ x < p ^ 3 ∧ y < p ∧
      (¬ (p : ℤ) ∣ 3 * (5 * (y : ℤ) ^ 2 - 24 * ((c : ℤ) - y) ^ 2)) ∧
      ((x : ℤ) ^ 3 + 5 * (y : ℤ) ^ 3 + 24 * ((c : ℤ) - y) ^ 3 ≡ (i.val : ℤ) [ZMOD p])) :
    ∃ x y z : ℕ, x < p ^ 3 ∧ y < p ^ 3 ∧ z < p ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ 3 = r := by
  let i : Fin p := ⟨r % p, Nat.mod_lt _ hp.pos⟩
  let t := rows[i.val]!.1
  let y := rows[i.val]!.2
  let c := p ^ 3 - 1
  let x := t ^ 3 - c
  obtain ⟨hc, hx, hy, hslope, hmod⟩ := hrows i
  have hsum : x + c = t ^ 3 := Nat.sub_add_cancel hc
  have hylt : (y : ℤ) < (p : ℤ) := by exact_mod_cast hy
  have hrem : (i.val : ℤ) ≡ (r : ℤ) [ZMOD p] := by
    have hdiv := congrArg (fun k : ℕ => (k : ℤ)) (Nat.mod_add_div r p)
    push_cast at hdiv
    apply Int.modEq_of_dvd
    refine ⟨(r / p : ℕ), ?_⟩
    dsimp [i]
    linarith
  exact boundedSmoothCubeLine p 3 r t x hp (by decide) hr hx hsum y (by positivity) hylt
    hslope (hmod.trans hrem)

private theorem primeCube61 (r : ℕ) (hr : r < 61 ^ 3) :
    ∃ x y z : ℕ, x < 61 ^ 3 ∧ y < 61 ^ 3 ∧ z < 61 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 61 ^ 3 = r := by
  exact coverFromSeedArray 61 r (by decide) hr
    #[(61, 53), (62, 35), (62, 37), (61, 2), (61, 14), (61, 4), (61, 38), (61, 15), (64, 5), (61, 45), (61, 8), (62, 14), (62, 4), (62, 38), (61, 36), (61, 11), (61, 12), (61, 5), (63, 23), (61, 10), (61, 9), (62, 36), (61, 23), (62, 12), (61, 57), (67, 38), (61, 18), (62, 9), (61, 40), (62, 23), (61, 13), (62, 57), (61, 27), (61, 26), (63, 0), (61, 31), (61, 24), (61, 25), (61, 0), (62, 27), (62, 26), (63, 21), (61, 7), (61, 52), (62, 25), (61, 21), (61, 59), (61, 6), (61, 22), (61, 33), (62, 52), (63, 35), (61, 44), (61, 51), (61, 54), (61, 35), (61, 37), (61, 60), (61, 1), (61, 43), (61, 46)] (by decide +kernel)

private theorem primeCube67 (r : ℕ) (hr : r < 67 ^ 3) :
    ∃ x y z : ℕ, x < 67 ^ 3 ∧ y < 67 ^ 3 ∧ z < 67 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 67 ^ 3 = r := by
  exact coverFromSeedArray 67 r (by decide) hr
    #[(68, 56), (67, 4), (67, 26), (67, 13), (68, 47), (67, 52), (67, 8), (67, 3), (67, 23), (68, 26),
      (68, 13), (69, 51), (67, 25), (68, 8), (67, 7), (67, 1), (67, 44), (69, 41), (67, 6), (67, 18),
      (67, 51), (67, 22), (68, 1), (67, 38), (67, 11), (68, 6), (67, 41), (68, 51), (68, 22), (67, 31),
      (67, 29), (68, 11), (69, 62), (67, 27), (69, 24), (67, 57), (67, 30), (68, 29), (67, 46), (67, 17),
      (67, 50), (67, 62), (68, 57), (67, 24), (67, 0), (67, 49), (68, 17), (67, 43), (68, 62), (69, 10),
      (68, 24), (67, 45), (67, 65), (67, 60), (67, 16), (69, 47), (67, 14), (67, 42), (67, 10), (68, 65),
      (67, 56), (67, 63), (67, 21), (67, 2), (67, 47), (67, 5), (67, 12)] (by decide +kernel)

private theorem primeCube73 (r : ℕ) (hr : r < 73 ^ 3) :
    ∃ x y z : ℕ, x < 73 ^ 3 ∧ y < 73 ^ 3 ∧ z < 73 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 73 ^ 3 = r := by
  exact coverFromSeedArray 73 r (by decide) hr
    #[(73, 43), (74, 10), (73, 30), (73, 6), (73, 57), (73, 11), (73, 53), (74, 43), (75, 56), (74, 30),
      (73, 56), (73, 17), (73, 47), (73, 7), (73, 63), (75, 38), (73, 22), (73, 38), (73, 20), (74, 47),
      (73, 28), (73, 37), (73, 4), (73, 67), (73, 16), (74, 20), (73, 13), (73, 14), (74, 37), (74, 4),
      (73, 8), (74, 16), (78, 6), (73, 1), (74, 14), (75, 69), (73, 23), (73, 69), (75, 15), (73, 66),
      (73, 15), (73, 5), (73, 45), (73, 33), (74, 69), (73, 21), (73, 44), (73, 60), (74, 5), (73, 19),
      (73, 0), (73, 35), (73, 65), (73, 26), (74, 60), (75, 29), (74, 19), (73, 29), (73, 55), (73, 25),
      (73, 3), (73, 52), (75, 24), (73, 39), (73, 24), (74, 55), (74, 25), (73, 10), (73, 41), (73, 72),
      (74, 39), (74, 24), (73, 58)] (by decide +kernel)

private theorem primeCube79 (r : ℕ) (hr : r < 79 ^ 3) :
    ∃ x y z : ℕ, x < 79 ^ 3 ∧ y < 79 ^ 3 ∧ z < 79 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 79 ^ 3 = r := by
  exact coverFromSeedArray 79 r (by decide) hr
    #[(79, 67), (80, 37), (79, 64), (79, 48), (79, 33), (79, 28), (80, 45), (79, 4), (79, 42), (79, 24),
      (80, 48), (80, 33), (80, 28), (79, 75), (79, 7), (79, 69), (80, 24), (79, 17), (82, 14), (81, 64),
      (79, 58), (79, 15), (79, 3), (79, 11), (79, 5), (79, 2), (81, 24), (79, 39), (79, 9), (79, 14),
      (79, 18), (79, 25), (80, 2), (79, 43), (79, 59), (79, 13), (79, 61), (79, 49), (79, 6), (81, 3),
      (80, 43), (79, 47), (80, 13), (79, 74), (79, 57), (79, 68), (81, 14), (81, 18), (80, 47), (79, 40),
      (79, 22), (79, 1), (80, 68), (79, 36), (79, 31), (79, 16), (79, 0), (80, 22), (79, 76), (79, 19),
      (80, 36), (79, 26), (79, 54), (79, 52), (79, 27), (80, 76), (80, 19), (81, 22), (79, 44), (79, 20),
      (80, 52), (80, 27), (81, 16), (79, 37), (79, 12), (79, 8), (79, 38), (82, 24), (79, 45)] (by decide +kernel)

private theorem primeCube97 (r : ℕ) (hr : r < 97 ^ 3) :
    ∃ x y z : ℕ, x < 97 ^ 3 ∧ y < 97 ^ 3 ∧ z < 97 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 97 ^ 3 = r := by
  exact coverFromSeedArray 97 r (by decide) hr
    #[(97, 20), (97, 5), (97, 76), (97, 8), (97, 45), (98, 79), (99, 16), (97, 11), (97, 1), (98, 76),
      (98, 8), (97, 88), (97, 70), (97, 64), (97, 42), (97, 83), (97, 9), (97, 27), (97, 19), (98, 70),
      (97, 80), (98, 42), (98, 83), (97, 10), (98, 27), (97, 36), (97, 68), (97, 6), (97, 17), (97, 52),
      (97, 35), (100, 76), (97, 13), (98, 68), (98, 6), (97, 40), (98, 52), (97, 4), (97, 93), (97, 14),
      (97, 37), (97, 78), (97, 56), (97, 50), (97, 32), (98, 93), (98, 14), (97, 22), (97, 12), (98, 56),
      (98, 50), (97, 75), (97, 15), (97, 44), (97, 16), (97, 3), (99, 11), (97, 41), (97, 38), (97, 24),
      (98, 44), (98, 16), (97, 39), (97, 67), (97, 55), (98, 38), (98, 24), (99, 19), (100, 14), (97, 77),
      (97, 25), (97, 33), (97, 2), (100, 32), (97, 0), (97, 90), (97, 60), (97, 30), (97, 23), (98, 2),
      (97, 21), (97, 87), (97, 95), (97, 43), (98, 30), (98, 23), (99, 4), (98, 21), (97, 57), (97, 53),
      (97, 81), (99, 56), (99, 50), (97, 96), (97, 26), (97, 79), (98, 53)] (by decide +kernel)

private theorem primeCube103 (r : ℕ) (hr : r < 103 ^ 3) :
    ∃ x y z : ℕ, x < 103 ^ 3 ∧ y < 103 ^ 3 ∧ z < 103 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 103 ^ 3 = r := by
  exact coverFromSeedArray 103 r (by decide) hr
    #[(103, 8), (106, 19), (103, 32), (104, 65), (104, 12), (104, 11), (104, 4), (103, 16), (103, 95), (104, 32),
      (103, 30), (103, 2), (103, 63), (103, 25), (104, 16), (103, 44), (103, 64), (103, 58), (104, 2), (103, 37),
      (103, 1), (103, 73), (104, 44), (103, 36), (103, 55), (106, 25), (104, 37), (103, 91), (104, 73), (103, 13),
      (103, 56), (103, 24), (103, 33), (103, 45), (103, 93), (106, 36), (103, 51), (103, 7), (104, 24), (104, 33),
      (103, 9), (104, 93), (103, 3), (103, 10), (103, 66), (103, 15), (103, 67), (103, 20), (103, 27), (104, 3),
      (103, 21), (104, 66), (104, 15), (103, 23), (103, 82), (104, 27), (103, 40), (103, 88), (103, 100), (103, 6),
      (103, 77), (103, 17), (106, 21), (103, 42), (104, 88), (104, 100), (103, 78), (103, 97), (104, 17), (103, 60),
      (103, 29), (103, 96), (106, 77), (103, 75), (103, 69), (103, 89), (104, 60), (103, 5), (103, 70), (103, 28),
      (103, 0), (104, 69), (103, 38), (103, 14), (104, 5), (104, 70), (104, 28), (104, 0), (103, 52), (104, 38),
      (103, 22), (103, 26), (103, 19), (103, 18), (103, 31), (103, 71), (107, 29), (104, 22), (103, 39), (103, 65),
      (103, 12), (103, 11), (103, 4)] (by decide +kernel)

private theorem primeCube109 (r : ℕ) (hr : r < 109 ^ 3) :
    ∃ x y z : ℕ, x < 109 ^ 3 ∧ y < 109 ^ 3 ∧ z < 109 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 109 ^ 3 = r := by
  exact coverFromSeedArray 109 r (by decide) hr
    #[(109, 47), (109, 7), (109, 105), (110, 108), (109, 58), (109, 101), (109, 30), (109, 82), (109, 64), (109, 84),
      (109, 61), (109, 54), (110, 101), (110, 30), (110, 82), (109, 16), (109, 55), (109, 3), (110, 54), (109, 19),
      (109, 5), (109, 73), (110, 16), (110, 55), (110, 3), (113, 67), (109, 36), (109, 91), (109, 53), (109, 9),
      (109, 45), (111, 13), (109, 1), (109, 100), (109, 21), (109, 39), (110, 9), (110, 45), (109, 56), (109, 51),
      (109, 104), (109, 26), (110, 39), (109, 6), (109, 33), (109, 42), (109, 4), (109, 2), (110, 26), (111, 24),
      (110, 6), (110, 33), (109, 22), (109, 90), (109, 76), (113, 105), (109, 92), (109, 40), (109, 12), (110, 22),
      (110, 90), (110, 76), (109, 41), (109, 34), (109, 11), (109, 31), (109, 13), (109, 65), (109, 103), (109, 37),
      (110, 34), (109, 99), (109, 52), (109, 48), (110, 65), (109, 87), (110, 37), (109, 96), (109, 80), (110, 52),
      (110, 48), (109, 67), (110, 87), (109, 14), (109, 24), (110, 80), (109, 0), (109, 60), (109, 25), (109, 10),
      (110, 14), (109, 102), (113, 51), (109, 46), (109, 20), (109, 35), (109, 95), (113, 33), (109, 71), (109, 81),
      (110, 46), (109, 28), (110, 35), (110, 95), (109, 15), (109, 108), (110, 81), (109, 8), (110, 28)] (by decide +kernel)

private theorem primeCube127 (r : ℕ) (hr : r < 127 ^ 3) :
    ∃ x y z : ℕ, x < 127 ^ 3 ∧ y < 127 ^ 3 ∧ z < 127 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 127 ^ 3 = r := by
  exact coverFromSeedArray 127 r (by decide) hr
    #[(127, 64), (128, 13), (128, 97), (127, 62), (127, 103), (127, 46), (127, 34), (128, 64), (127, 65), (127, 86),
      (127, 108), (127, 79), (128, 46), (128, 34), (127, 5), (127, 35), (127, 121), (128, 108), (127, 48), (131, 7),
      (127, 113), (127, 75), (127, 82), (127, 122), (129, 124), (128, 48), (127, 30), (127, 87), (127, 2), (128, 82),
      (127, 19), (127, 14), (127, 40), (127, 102), (128, 87), (128, 2), (129, 41), (128, 19), (127, 74), (128, 40),
      (127, 28), (127, 17), (127, 53), (130, 96), (129, 23), (127, 26), (127, 50), (128, 28), (127, 99), (128, 53),
      (127, 21), (127, 8), (128, 26), (128, 50), (127, 18), (127, 38), (127, 43), (128, 21), (127, 124), (129, 9),
      (130, 77), (128, 18), (128, 38), (127, 96), (127, 24), (127, 57), (127, 27), (129, 101), (127, 1), (127, 92),
      (127, 41), (128, 24), (128, 57), (127, 76), (127, 116), (127, 123), (127, 85), (128, 41), (127, 23), (130, 68),
      (127, 77), (127, 36), (127, 66), (128, 85), (129, 55), (127, 119), (127, 90), (127, 112), (127, 6), (128, 66),
      (127, 37), (127, 25), (127, 95), (127, 9), (128, 112), (128, 6), (127, 7), (128, 37), (128, 25), (127, 68),
      (127, 72), (127, 101), (127, 58), (127, 49), (127, 0), (127, 16), (127, 15), (127, 29), (127, 10), (127, 11),
      (128, 49), (127, 73), (127, 125), (128, 15), (127, 51), (127, 4), (127, 39), (127, 56), (127, 55), (127, 71),
      (127, 22), (127, 13), (127, 97), (127, 126), (127, 3), (128, 55), (128, 71)] (by decide +kernel)

private theorem primeCube139 (r : ℕ) (hr : r < 139 ^ 3) :
    ∃ x y z : ℕ, x < 139 ^ 3 ∧ y < 139 ^ 3 ∧ z < 139 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 139 ^ 3 = r := by
  exact coverFromSeedArray 139 r (by decide) hr
    #[(139, 97), (139, 41), (140, 132), (139, 77), (139, 46), (139, 101), (139, 104), (139, 90), (139, 16), (141, 60),
      (139, 107), (140, 46), (140, 101), (139, 106), (139, 89), (140, 16), (142, 98), (139, 88), (141, 137), (139, 40),
      (139, 105), (139, 91), (139, 94), (139, 10), (139, 118), (141, 7), (139, 15), (139, 98), (140, 91), (139, 5),
      (139, 42), (139, 57), (139, 63), (140, 15), (139, 120), (139, 13), (139, 108), (139, 53), (140, 57), (140, 63),
      (139, 66), (140, 120), (139, 58), (140, 108), (140, 53), (139, 84), (141, 106), (139, 126), (139, 79), (139, 25),
      (139, 56), (139, 135), (139, 62), (139, 64), (139, 124), (140, 79), (139, 33), (140, 56), (139, 136), (139, 39),
      (139, 24), (139, 19), (141, 5), (140, 33), (139, 30), (139, 52), (140, 39), (140, 24), (140, 19), (141, 108),
      (139, 18), (139, 121), (139, 115), (139, 11), (139, 55), (141, 58), (142, 47), (139, 6), (139, 35), (139, 9),
      (139, 82), (139, 92), (141, 25), (139, 28), (140, 6), (139, 103), (139, 113), (139, 47), (139, 2), (139, 48),
      (140, 28), (141, 136), (139, 1), (139, 45), (139, 80), (139, 74), (139, 38), (141, 30), (141, 52), (140, 1),
      (140, 45), (139, 4), (139, 26), (140, 38), (141, 121), (139, 20), (139, 32), (139, 17), (139, 59), (140, 26),
      (139, 23), (141, 35), (139, 71), (139, 131), (139, 133), (139, 60), (139, 0), (139, 31), (139, 116), (139, 69),
      (140, 131), (139, 111), (140, 60), (140, 0), (139, 137), (140, 116), (139, 129), (141, 80), (140, 111), (139, 3),
      (139, 87), (139, 7), (139, 75), (140, 129), (139, 132), (139, 138), (139, 14), (139, 51), (140, 7)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube151 (r : ℕ) (hr : r < 151 ^ 3) :
    ∃ x y z : ℕ, x < 151 ^ 3 ∧ y < 151 ^ 3 ∧ z < 151 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 151 ^ 3 = r := by
  exact coverFromSeedArray 151 r (by decide) hr
    #[(153, 71), (152, 20), (152, 119), (152, 150), (151, 39), (151, 12), (151, 74), (151, 57), (151, 30), (154, 103),
      (153, 142), (152, 39), (152, 12), (151, 127), (151, 8), (151, 36), (151, 70), (151, 101), (151, 49), (153, 31),
      (151, 51), (151, 100), (152, 36), (152, 70), (152, 101), (152, 49), (151, 82), (151, 71), (151, 35), (153, 129),
      (151, 29), (151, 9), (153, 117), (151, 107), (151, 44), (151, 69), (155, 97), (151, 142), (151, 88), (151, 4),
      (151, 21), (152, 44), (151, 85), (153, 125), (151, 96), (151, 116), (151, 31), (151, 24), (151, 47), (152, 85),
      (151, 52), (151, 54), (151, 134), (151, 66), (151, 75), (151, 121), (151, 129), (151, 42), (151, 46), (151, 117),
      (152, 66), (151, 105), (152, 121), (152, 129), (152, 42), (151, 11), (151, 63), (151, 14), (152, 105), (151, 56),
      (151, 125), (153, 58), (151, 50), (151, 122), (152, 14), (151, 28), (152, 56), (151, 43), (153, 23), (151, 128),
      (152, 122), (151, 97), (151, 123), (153, 3), (151, 92), (153, 15), (151, 10), (154, 9), (151, 41), (152, 123),
      (151, 98), (151, 19), (153, 124), (151, 95), (151, 13), (152, 41), (151, 55), (151, 6), (151, 58), (153, 78),
      (152, 95), (152, 13), (151, 115), (152, 55), (151, 103), (151, 23), (151, 27), (151, 91), (151, 99), (151, 145),
      (151, 3), (151, 86), (151, 15), (151, 17), (152, 91), (151, 16), (151, 1), (151, 38), (151, 104), (151, 124),
      (152, 17), (151, 89), (152, 16), (151, 5), (151, 65), (151, 132), (151, 78), (155, 100), (151, 0), (151, 25),
      (151, 113), (152, 65), (151, 60), (151, 37), (155, 35), (151, 34), (151, 73), (151, 138), (153, 8), (152, 60),
      (152, 37), (153, 101), (151, 120), (151, 18), (152, 138), (151, 20), (151, 119), (151, 150), (151, 2), (151, 7),
      (151, 93)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube157 (r : ℕ) (hr : r < 157 ^ 3) :
    ∃ x y z : ℕ, x < 157 ^ 3 ∧ y < 157 ^ 3 ∧ z < 157 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 157 ^ 3 = r := by
  exact coverFromSeedArray 157 r (by decide) hr
    #[(157, 90), (157, 99), (157, 73), (157, 32), (158, 120), (157, 94), (157, 50), (158, 90), (158, 99), (157, 148),
      (157, 70), (157, 111), (157, 113), (157, 3), (157, 20), (157, 153), (157, 150), (157, 78), (157, 56), (158, 113),
      (158, 3), (157, 2), (158, 153), (158, 150), (158, 78), (158, 56), (159, 40), (160, 9), (158, 2), (160, 79),
      (157, 12), (159, 42), (159, 82), (157, 115), (157, 93), (157, 21), (157, 18), (157, 151), (157, 11), (157, 58),
      (157, 60), (157, 101), (157, 23), (158, 18), (158, 151), (157, 121), (157, 77), (158, 60), (157, 139), (157, 98),
      (157, 43), (157, 35), (158, 121), (157, 29), (157, 51), (157, 15), (157, 9), (158, 43), (157, 79), (157, 87),
      (157, 53), (157, 10), (157, 61), (158, 9), (157, 67), (158, 79), (157, 16), (157, 71), (158, 10), (157, 145),
      (159, 152), (157, 6), (160, 31), (157, 143), (157, 14), (157, 125), (157, 48), (157, 114), (157, 103), (160, 45),
      (157, 13), (157, 19), (158, 125), (157, 40), (158, 114), (157, 97), (160, 106), (158, 13), (157, 42), (157, 82),
      (158, 40), (159, 118), (157, 34), (157, 65), (157, 147), (158, 42), (158, 82), (157, 132), (157, 119), (157, 59),
      (157, 85), (157, 31), (157, 38), (159, 32), (157, 7), (158, 119), (157, 95), (157, 140), (157, 45), (157, 112),
      (157, 52), (157, 39), (159, 113), (158, 95), (157, 24), (157, 106), (157, 137), (158, 52), (158, 39), (157, 89),
      (157, 129), (158, 24), (158, 106), (157, 74), (160, 88), (157, 131), (158, 89), (157, 152), (157, 1), (160, 99),
      (157, 68), (157, 57), (157, 25), (157, 46), (157, 0), (157, 28), (159, 18), (157, 8), (158, 57), (157, 26),
      (158, 46), (157, 100), (157, 75), (160, 153), (157, 104), (159, 121), (157, 110), (157, 4), (157, 118), (157, 84),
      (157, 17), (158, 104), (157, 5), (157, 88), (157, 120), (157, 142), (158, 84)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube163 (r : ℕ) (hr : r < 163 ^ 3) :
    ∃ x y z : ℕ, x < 163 ^ 3 ∧ y < 163 ^ 3 ∧ z < 163 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 163 ^ 3 = r := by
  exact coverFromSeedArray 163 r (by decide) hr
    #[(164, 93), (164, 49), (163, 17), (163, 159), (166, 160), (163, 154), (163, 5), (163, 150), (163, 87), (164, 17),
      (163, 36), (166, 77), (163, 134), (163, 102), (164, 150), (163, 42), (165, 132), (163, 31), (163, 38), (163, 78),
      (164, 102), (163, 6), (164, 42), (163, 7), (163, 138), (164, 38), (163, 73), (165, 129), (163, 22), (163, 122),
      (163, 58), (163, 118), (165, 90), (163, 113), (163, 92), (164, 22), (164, 122), (164, 58), (163, 91), (166, 45),
      (163, 14), (164, 92), (163, 54), (163, 16), (163, 63), (163, 2), (163, 21), (163, 156), (163, 39), (164, 54),
      (163, 144), (163, 111), (163, 40), (164, 21), (164, 156), (164, 39), (166, 29), (164, 144), (163, 160), (163, 28),
      (165, 53), (163, 8), (163, 130), (163, 65), (163, 146), (163, 77), (163, 11), (163, 3), (163, 117), (163, 25),
      (163, 86), (163, 115), (163, 15), (164, 11), (163, 75), (164, 117), (163, 37), (164, 86), (163, 137), (163, 41),
      (163, 19), (163, 145), (163, 148), (164, 37), (163, 99), (163, 143), (163, 12), (164, 19), (164, 145), (163, 80),
      (163, 119), (164, 99), (163, 4), (163, 45), (165, 38), (163, 27), (163, 140), (163, 35), (166, 116), (164, 4),
      (164, 45), (166, 46), (163, 57), (163, 132), (163, 82), (165, 122), (163, 64), (163, 105), (168, 25), (163, 153),
      (163, 29), (164, 82), (166, 159), (163, 97), (163, 129), (163, 10), (164, 153), (163, 124), (163, 127), (163, 90),
      (163, 68), (163, 135), (164, 10), (163, 72), (164, 124), (163, 34), (164, 90), (163, 66), (163, 157), (163, 23),
      (163, 84), (163, 120), (163, 106), (163, 98), (163, 20), (163, 126), (163, 44), (163, 142), (163, 48), (164, 106),
      (163, 0), (163, 112), (164, 126), (164, 44), (164, 142), (164, 48), (165, 86), (163, 53), (163, 161), (163, 128),
      (165, 75), (163, 50), (163, 116), (163, 88), (163, 62), (163, 46), (163, 93), (163, 49), (164, 50), (163, 95),
      (164, 88), (163, 18), (164, 46)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube181 (r : ℕ) (hr : r < 181 ^ 3) :
    ∃ x y z : ℕ, x < 181 ^ 3 ∧ y < 181 ^ 3 ∧ z < 181 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 181 ^ 3 = r := by
  exact coverFromSeedArray 181 r (by decide) hr
    #[(181, 149), (182, 35), (182, 1), (182, 180), (181, 20), (181, 97), (181, 31), (181, 135), (181, 171), (181, 151),
      (183, 31), (181, 24), (181, 54), (181, 32), (181, 41), (182, 171), (182, 151), (181, 23), (181, 109), (181, 82),
      (181, 90), (181, 25), (181, 15), (181, 81), (181, 118), (182, 109), (181, 10), (181, 123), (182, 25), (181, 33),
      (181, 48), (181, 174), (181, 69), (181, 144), (181, 64), (181, 146), (181, 4), (181, 142), (182, 174), (181, 43),
      (181, 137), (182, 64), (181, 94), (182, 4), (181, 51), (181, 62), (182, 43), (181, 46), (181, 3), (181, 42),
      (181, 124), (181, 44), (181, 119), (181, 14), (181, 56), (181, 38), (182, 42), (181, 65), (181, 178), (182, 119),
      (181, 70), (181, 80), (181, 173), (181, 163), (181, 98), (181, 72), (181, 79), (181, 165), (182, 80), (182, 173),
      (181, 147), (181, 49), (181, 134), (181, 164), (182, 165), (181, 37), (181, 17), (181, 12), (181, 157), (181, 91),
      (181, 168), (183, 12), (182, 37), (182, 17), (181, 39), (182, 157), (182, 91), (182, 168), (181, 8), (181, 6),
      (181, 153), (181, 138), (181, 125), (181, 28), (181, 167), (182, 8), (182, 6), (181, 128), (182, 138), (181, 9),
      (181, 141), (182, 167), (181, 133), (183, 9), (181, 59), (184, 38), (182, 9), (181, 7), (181, 103), (181, 71),
      (181, 52), (181, 175), (181, 166), (181, 29), (181, 18), (182, 103), (181, 83), (181, 2), (181, 76), (182, 166),
      (182, 29), (181, 34), (181, 30), (182, 83), (182, 2), (182, 76), (181, 61), (184, 12), (181, 16), (182, 30),
      (183, 61), (185, 39), (181, 121), (181, 67), (184, 39), (182, 16), (183, 121), (181, 122), (184, 8), (181, 68),
      (182, 67), (183, 122), (184, 125), (181, 158), (181, 154), (187, 135), (182, 68), (181, 74), (181, 5), (181, 105),
      (182, 158), (181, 131), (181, 45), (181, 22), (181, 13), (181, 136), (181, 117), (181, 85), (181, 0), (182, 45),
      (182, 22), (181, 129), (182, 136), (181, 55), (182, 85), (181, 47), (181, 179), (183, 55), (181, 60), (183, 47),
      (182, 55), (181, 21), (181, 160), (181, 63), (181, 50), (181, 35), (181, 1), (181, 180), (182, 21), (182, 160),
      (182, 63)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube193 (r : ℕ) (hr : r < 193 ^ 3) :
    ∃ x y z : ℕ, x < 193 ^ 3 ∧ y < 193 ^ 3 ∧ z < 193 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 193 ^ 3 = r := by
  exact coverFromSeedArray 193 r (by decide) hr
    #[(194, 97), (194, 180), (193, 81), (193, 31), (193, 140), (193, 109), (193, 46), (193, 1), (193, 64), (193, 149),
      (193, 68), (194, 140), (193, 17), (193, 32), (193, 176), (194, 64), (193, 148), (194, 68), (193, 15), (194, 17),
      (193, 38), (194, 176), (193, 151), (193, 4), (195, 163), (194, 15), (193, 24), (194, 38), (193, 27), (193, 118),
      (193, 48), (193, 18), (193, 23), (194, 24), (193, 16), (193, 25), (194, 118), (193, 104), (194, 18), (194, 23),
      (195, 121), (193, 93), (193, 39), (193, 7), (194, 104), (195, 56), (193, 44), (193, 60), (193, 146), (193, 150),
      (193, 168), (193, 54), (193, 155), (193, 98), (194, 60), (194, 146), (193, 102), (194, 168), (193, 190), (193, 113),
      (194, 98), (196, 177), (193, 131), (193, 80), (193, 29), (194, 190), (194, 113), (193, 47), (193, 163), (194, 131),
      (193, 58), (194, 29), (195, 59), (193, 62), (193, 5), (193, 106), (193, 185), (193, 10), (193, 14), (193, 100),
      (193, 116), (194, 5), (194, 106), (193, 153), (193, 121), (193, 67), (194, 100), (194, 116), (195, 173), (193, 56),
      (194, 153), (193, 33), (193, 144), (195, 117), (193, 137), (193, 142), (193, 52), (193, 42), (193, 41), (194, 144),
      (193, 136), (194, 137), (194, 142), (193, 103), (193, 9), (194, 41), (193, 40), (194, 136), (193, 145), (195, 178),
      (193, 12), (194, 9), (193, 177), (193, 128), (193, 143), (194, 145), (193, 59), (193, 11), (193, 96), (193, 8),
      (193, 114), (193, 51), (193, 20), (193, 34), (193, 79), (194, 96), (194, 8), (194, 114), (194, 51), (194, 20),
      (193, 105), (193, 125), (193, 173), (193, 63), (195, 191), (193, 13), (193, 90), (193, 117), (193, 26), (193, 75),
      (193, 188), (193, 162), (194, 13), (194, 90), (193, 3), (193, 69), (193, 86), (193, 124), (193, 110), (193, 132),
      (193, 171), (194, 3), (193, 111), (193, 178), (193, 37), (194, 110), (193, 95), (194, 171), (195, 149), (193, 21),
      (193, 139), (194, 37), (195, 32), (193, 65), (196, 151), (193, 2), (193, 175), (193, 22), (196, 24), (193, 182),
      (193, 0), (193, 50), (193, 36), (193, 74), (193, 91), (193, 30), (194, 182), (194, 0), (193, 191), (193, 165),
      (193, 85), (193, 134), (193, 43), (193, 6), (193, 99), (194, 191), (193, 97), (193, 180), (193, 35), (193, 55),
      (194, 6), (194, 99), (195, 7)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube199 (r : ℕ) (hr : r < 199 ^ 3) :
    ∃ x y z : ℕ, x < 199 ^ 3 ∧ y < 199 ^ 3 ∧ z < 199 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 199 ^ 3 = r := by
  exact coverFromSeedArray 199 r (by decide) hr
    #[(199, 53), (200, 61), (199, 85), (199, 159), (200, 166), (199, 113), (199, 59), (200, 53), (199, 111), (199, 11),
      (199, 75), (201, 16), (199, 54), (199, 1), (201, 35), (199, 27), (199, 101), (200, 75), (199, 17), (199, 5),
      (199, 128), (199, 20), (199, 187), (199, 74), (199, 125), (199, 146), (199, 68), (200, 128), (199, 116), (200, 187),
      (199, 81), (199, 122), (200, 146), (199, 22), (199, 162), (199, 28), (199, 115), (200, 81), (200, 122), (199, 51),
      (200, 22), (199, 186), (199, 32), (199, 138), (199, 43), (199, 100), (200, 51), (199, 63), (200, 186), (199, 65),
      (199, 147), (200, 43), (199, 95), (199, 46), (199, 13), (199, 171), (199, 77), (200, 147), (199, 196), (199, 76),
      (200, 46), (199, 160), (200, 171), (200, 77), (199, 18), (199, 153), (200, 76), (201, 151), (200, 160), (201, 34),
      (199, 102), (199, 44), (199, 36), (199, 124), (199, 177), (201, 9), (201, 62), (200, 102), (200, 44), (199, 16),
      (199, 152), (200, 177), (199, 35), (199, 67), (201, 33), (201, 168), (199, 78), (199, 96), (199, 148), (200, 35),
      (199, 41), (199, 12), (199, 55), (199, 103), (199, 72), (200, 148), (199, 176), (199, 155), (199, 23), (200, 55),
      (200, 103), (199, 191), (199, 21), (199, 19), (200, 155), (199, 141), (201, 7), (199, 4), (199, 126), (199, 60),
      (199, 182), (202, 147), (199, 45), (201, 71), (199, 167), (199, 156), (199, 194), (200, 182), (201, 64), (199, 50),
      (199, 31), (199, 10), (200, 156), (199, 114), (199, 83), (199, 131), (199, 49), (199, 145), (200, 10), (199, 38),
      (199, 90), (199, 108), (200, 131), (200, 49), (199, 119), (199, 151), (200, 38), (199, 34), (199, 170), (201, 111),
      (201, 11), (200, 119), (200, 151), (199, 9), (199, 62), (199, 42), (199, 142), (199, 84), (202, 96), (201, 17),
      (200, 9), (200, 62), (199, 33), (199, 168), (200, 84), (201, 125), (199, 26), (201, 68), (199, 110), (199, 189),
      (200, 168), (199, 109), (199, 15), (199, 173), (199, 140), (199, 91), (200, 189), (199, 39), (199, 121), (200, 15),
      (199, 52), (200, 140), (199, 86), (199, 143), (199, 7), (199, 154), (199, 0), (200, 52), (199, 47), (200, 86),
      (200, 143), (199, 71), (199, 14), (199, 24), (199, 117), (200, 47), (199, 64), (199, 80), (200, 71), (199, 2),
      (200, 24), (199, 118), (199, 3), (199, 61), (199, 112), (199, 198), (199, 166), (199, 58), (199, 181)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube211 (r : ℕ) (hr : r < 211 ^ 3) :
    ∃ x y z : ℕ, x < 211 ^ 3 ∧ y < 211 ^ 3 ∧ z < 211 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 211 ^ 3 = r := by
  exact coverFromSeedArray 211 r (by decide) hr
    #[(211, 89), (212, 45), (212, 182), (212, 64), (211, 143), (211, 113), (211, 150), (211, 18), (211, 152), (211, 84),
      (211, 39), (211, 100), (211, 12), (211, 179), (211, 51), (211, 17), (212, 84), (211, 47), (211, 15), (211, 28),
      (211, 132), (211, 25), (211, 38), (211, 6), (212, 47), (211, 1), (211, 2), (211, 85), (211, 41), (211, 164),
      (211, 14), (211, 180), (211, 112), (211, 35), (211, 114), (211, 96), (211, 121), (212, 14), (212, 180), (212, 112),
      (211, 175), (211, 20), (211, 173), (212, 121), (211, 54), (211, 82), (211, 8), (211, 62), (211, 201), (212, 173),
      (211, 40), (211, 16), (212, 82), (211, 177), (212, 62), (211, 55), (211, 30), (211, 124), (211, 208), (213, 195),
      (212, 177), (217, 124), (211, 46), (211, 53), (211, 4), (211, 10), (211, 21), (213, 58), (211, 206), (211, 159),
      (212, 53), (211, 24), (211, 138), (211, 187), (219, 209), (211, 76), (211, 69), (211, 3), (211, 98), (212, 138),
      (212, 187), (215, 126), (212, 76), (211, 103), (211, 5), (211, 22), (220, 37), (213, 63), (213, 202), (213, 45),
      (211, 79), (212, 5), (212, 22), (211, 80), (211, 204), (211, 199), (215, 119), (212, 79), (215, 209), (211, 95),
      (212, 80), (211, 194), (211, 92), (213, 152), (211, 198), (213, 39), (211, 190), (211, 157), (211, 135), (211, 27),
      (211, 139), (212, 198), (211, 109), (211, 9), (211, 174), (212, 135), (211, 81), (212, 139), (211, 71), (211, 104),
      (211, 131), (212, 174), (213, 85), (211, 88), (211, 19), (211, 163), (211, 101), (211, 34), (211, 86), (213, 114),
      (212, 88), (211, 133), (211, 160), (211, 57), (212, 34), (211, 183), (213, 20), (211, 90), (211, 44), (211, 155),
      (212, 57), (211, 125), (211, 26), (211, 129), (211, 107), (211, 74), (212, 155), (211, 66), (212, 125), (211, 172),
      (211, 70), (212, 107), (211, 169), (213, 208), (212, 66), (215, 173), (211, 65), (211, 60), (211, 184), (212, 169),
      (213, 10), (211, 94), (217, 184), (212, 65), (212, 60), (212, 184), (211, 31), (211, 48), (211, 99), (215, 30),
      (213, 76), (213, 69), (213, 3), (211, 166), (211, 50), (211, 195), (211, 188), (215, 4), (211, 77), (211, 126),
      (211, 29), (212, 50), (211, 105), (211, 58), (215, 24), (211, 32), (211, 43), (211, 49), (211, 0), (211, 7),
      (212, 58), (215, 98), (212, 32), (211, 56), (211, 119), (211, 23), (211, 209), (213, 92), (211, 87), (213, 198),
      (211, 37), (211, 13), (212, 23), (211, 63), (211, 202), (211, 45), (211, 182), (211, 64), (212, 13), (211, 91),
      (211, 11)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube223 (r : ℕ) (hr : r < 223 ^ 3) :
    ∃ x y z : ℕ, x < 223 ^ 3 ∧ y < 223 ^ 3 ∧ z < 223 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 223 ^ 3 = r := by
  exact coverFromSeedArray 223 r (by decide) hr
    #[(223, 102), (225, 33), (223, 55), (223, 29), (223, 70), (223, 23), (223, 8), (223, 75), (227, 197), (223, 213),
      (224, 29), (224, 70), (223, 32), (223, 169), (224, 75), (223, 110), (223, 86), (226, 135), (223, 147), (223, 89),
      (223, 16), (225, 137), (224, 110), (224, 86), (225, 190), (224, 147), (223, 100), (224, 16), (223, 120), (225, 114),
      (223, 39), (223, 175), (223, 58), (224, 100), (225, 43), (223, 74), (223, 84), (223, 1), (224, 175), (223, 200),
      (223, 10), (225, 76), (224, 74), (223, 132), (223, 101), (225, 141), (223, 106), (223, 38), (223, 37), (223, 160),
      (223, 159), (223, 91), (227, 26), (223, 96), (223, 65), (224, 37), (224, 160), (223, 53), (223, 220), (225, 102),
      (223, 99), (223, 113), (223, 2), (225, 70), (224, 53), (223, 139), (223, 22), (223, 12), (224, 113), (223, 77),
      (226, 69), (223, 97), (224, 139), (224, 22), (224, 12), (225, 86), (224, 77), (223, 24), (223, 108), (223, 50),
      (228, 110), (223, 31), (223, 87), (226, 141), (223, 28), (223, 80), (224, 50), (225, 120), (223, 207), (224, 87),
      (223, 122), (223, 189), (223, 174), (223, 127), (223, 94), (223, 142), (225, 1), (223, 95), (223, 215), (223, 131),
      (223, 193), (223, 198), (224, 142), (225, 101), (224, 95), (224, 215), (223, 40), (224, 193), (223, 90), (223, 184),
      (223, 72), (223, 56), (223, 17), (223, 211), (227, 29), (223, 121), (224, 184), (223, 163), (224, 56), (223, 115),
      (223, 197), (223, 45), (223, 154), (223, 79), (223, 128), (223, 5), (223, 149), (223, 83), (224, 45), (223, 18),
      (223, 182), (224, 128), (223, 7), (223, 47), (224, 83), (223, 60), (224, 18), (223, 61), (223, 64), (224, 7),
      (223, 105), (223, 63), (224, 60), (223, 135), (224, 61), (223, 46), (223, 170), (223, 36), (224, 63), (223, 81),
      (223, 206), (223, 20), (223, 172), (224, 170), (223, 78), (223, 164), (223, 171), (224, 206), (223, 93), (223, 57),
      (223, 210), (223, 3), (223, 9), (224, 171), (223, 26), (223, 33), (223, 119), (224, 210), (223, 25), (223, 54),
      (223, 214), (223, 116), (224, 33), (223, 161), (223, 27), (223, 44), (224, 54), (223, 62), (224, 116), (223, 134),
      (223, 19), (224, 27), (223, 133), (223, 68), (224, 62), (223, 137), (224, 134), (223, 150), (223, 190), (224, 133),
      (223, 15), (223, 179), (224, 137), (223, 114), (223, 48), (223, 11), (223, 69), (223, 118), (223, 43), (223, 109),
      (223, 0), (223, 82), (224, 11), (223, 34), (224, 118), (223, 76), (224, 109), (223, 209), (223, 6), (223, 141),
      (223, 125), (223, 13), (223, 107), (225, 78), (223, 49), (224, 6), (224, 141), (224, 125), (224, 13), (223, 222),
      (223, 4), (223, 66), (223, 205)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube229 (r : ℕ) (hr : r < 229 ^ 3) :
    ∃ x y z : ℕ, x < 229 ^ 3 ∧ y < 229 ^ 3 ∧ z < 229 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 229 ^ 3 = r := by
  exact coverFromSeedArray 229 r (by decide) hr
    #[(231, 29), (230, 50), (229, 212), (229, 64), (230, 83), (229, 105), (229, 124), (229, 75), (229, 42), (230, 212),
      (230, 64), (232, 78), (230, 105), (230, 124), (229, 17), (229, 96), (229, 108), (231, 214), (229, 99), (229, 36),
      (232, 46), (229, 20), (229, 5), (229, 57), (229, 51), (230, 99), (229, 114), (229, 9), (230, 20), (230, 5),
      (229, 94), (229, 25), (229, 32), (229, 145), (229, 41), (229, 87), (231, 122), (229, 90), (229, 170), (229, 80),
      (229, 149), (229, 209), (229, 72), (229, 1), (229, 78), (229, 66), (230, 80), (229, 14), (229, 104), (230, 72),
      (229, 52), (229, 40), (229, 81), (229, 46), (229, 138), (229, 198), (229, 38), (229, 177), (229, 28), (230, 81),
      (229, 21), (229, 77), (229, 202), (229, 86), (229, 93), (229, 24), (232, 119), (230, 21), (229, 91), (229, 4),
      (230, 86), (229, 67), (229, 61), (229, 113), (229, 30), (230, 91), (229, 82), (229, 19), (230, 67), (229, 10),
      (229, 2), (229, 101), (231, 209), (230, 82), (230, 19), (231, 78), (230, 10), (229, 76), (229, 43), (229, 223),
      (229, 13), (231, 52), (229, 54), (229, 135), (230, 76), (230, 43), (229, 15), (230, 13), (229, 35), (229, 119),
      (229, 225), (229, 68), (231, 77), (229, 107), (229, 47), (229, 33), (229, 189), (230, 225), (230, 68), (229, 55),
      (229, 12), (230, 47), (230, 33), (229, 18), (231, 113), (229, 92), (230, 55), (230, 12), (229, 118), (229, 133),
      (229, 187), (229, 115), (230, 92), (229, 16), (229, 56), (230, 118), (229, 201), (229, 196), (229, 95), (231, 43),
      (229, 211), (229, 219), (232, 34), (229, 111), (230, 196), (230, 95), (229, 89), (229, 65), (229, 188), (229, 190),
      (229, 144), (231, 225), (231, 68), (229, 176), (230, 65), (229, 110), (230, 190), (229, 112), (229, 130), (229, 48),
      (229, 58), (229, 79), (230, 110), (229, 127), (230, 112), (229, 180), (230, 48), (230, 58), (229, 161), (229, 84),
      (229, 44), (229, 185), (229, 59), (229, 162), (229, 74), (229, 34), (229, 186), (230, 44), (230, 185), (229, 167),
      (230, 162), (229, 197), (230, 34), (229, 39), (229, 60), (229, 70), (229, 217), (229, 6), (230, 197), (229, 8),
      (230, 39), (229, 171), (230, 70), (230, 217), (229, 203), (229, 157), (229, 159), (229, 53), (229, 29), (231, 130),
      (231, 48), (229, 7), (230, 157), (229, 128), (229, 136), (230, 29), (229, 23), (229, 151), (229, 146), (231, 161),
      (229, 62), (229, 102), (231, 185), (229, 3), (229, 160), (229, 214), (229, 0), (230, 62), (230, 102), (229, 26),
      (230, 3), (229, 100), (230, 214), (230, 0), (229, 73), (229, 63), (230, 26), (231, 217), (229, 158), (229, 85),
      (229, 71), (229, 11), (230, 63), (229, 50), (229, 122), (229, 183), (229, 83), (230, 71), (229, 103)] (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem primeCube241 (r : ℕ) (hr : r < 241 ^ 3) :
    ∃ x y z : ℕ, x < 241 ^ 3 ∧ y < 241 ^ 3 ∧ z < 241 ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % 241 ^ 3 = r := by
  exact coverFromSeedArray 241 r (by decide) hr
    #[(241, 114), (242, 113), (241, 116), (242, 142), (241, 176), (241, 173), (244, 57), (241, 8), (241, 56), (241, 55),
      (241, 187), (241, 88), (241, 32), (243, 56), (242, 8), (242, 56), (241, 12), (241, 90), (241, 63), (241, 101),
      (241, 221), (241, 5), (241, 84), (242, 12), (241, 212), (242, 63), (241, 109), (242, 221), (242, 5), (242, 84),
      (241, 15), (241, 64), (241, 7), (242, 109), (241, 38), (241, 75), (241, 66), (241, 17), (242, 64), (241, 78),
      (243, 75), (241, 67), (242, 75), (242, 66), (242, 17), (245, 166), (241, 3), (241, 172), (242, 67), (241, 10),
      (244, 15), (241, 194), (241, 178), (241, 158), (241, 128), (241, 1), (241, 126), (243, 178), (241, 238), (241, 39),
      (241, 111), (242, 128), (241, 52), (241, 150), (241, 22), (241, 162), (241, 27), (241, 177), (243, 150), (241, 35),
      (241, 58), (241, 94), (242, 162), (241, 40), (241, 50), (241, 65), (242, 35), (242, 58), (241, 13), (241, 6),
      (242, 40), (241, 107), (241, 83), (243, 13), (241, 219), (241, 45), (241, 179), (241, 48), (241, 237), (241, 144),
      (241, 215), (241, 95), (242, 45), (242, 179), (241, 42), (241, 163), (241, 234), (241, 141), (241, 89), (241, 171),
      (241, 60), (241, 159), (242, 163), (241, 54), (241, 30), (242, 89), (241, 131), (241, 124), (242, 159), (243, 30),
      (241, 72), (241, 87), (241, 37), (242, 131), (241, 43), (241, 79), (241, 2), (242, 72), (241, 201), (241, 33),
      (241, 155), (241, 115), (241, 228), (241, 85), (243, 33), (241, 26), (241, 76), (241, 140), (242, 115), (241, 11),
      (241, 136), (241, 9), (241, 220), (241, 200), (241, 184), (243, 136), (241, 91), (242, 136), (241, 206), (241, 134),
      (242, 200), (242, 184), (244, 228), (242, 91), (241, 70), (242, 206), (241, 59), (244, 140), (241, 120), (241, 44),
      (241, 62), (241, 19), (244, 220), (241, 130), (241, 73), (241, 51), (242, 44), (242, 62), (242, 19), (241, 28),
      (242, 130), (241, 166), (242, 51), (241, 53), (241, 132), (241, 157), (241, 36), (241, 74), (241, 47), (241, 125),
      (242, 53), (242, 132), (242, 157), (241, 105), (241, 16), (241, 191), (241, 34), (241, 81), (241, 129), (243, 16),
      (241, 205), (241, 202), (242, 191), (241, 21), (242, 81), (241, 23), (243, 202), (242, 205), (242, 202), (241, 138),
      (242, 21), (241, 24), (241, 143), (244, 105), (243, 138), (241, 160), (242, 138), (241, 164), (241, 119), (241, 80),
      (241, 139), (241, 14), (242, 160), (241, 41), (242, 164), (241, 217), (241, 231), (241, 169), (241, 137), (241, 25),
      (241, 31), (243, 231), (242, 217), (241, 4), (242, 169), (242, 137), (241, 106), (241, 68), (241, 0), (241, 209),
      (241, 147), (241, 161), (243, 68), (241, 96), (242, 68), (241, 123), (241, 239), (241, 57), (241, 18), (241, 214),
      (242, 96), (241, 218), (242, 123), (242, 239), (241, 235), (241, 113), (242, 214), (241, 142), (242, 218), (243, 235),
      (243, 113)] (by decide +kernel)

/-- Coverage at the nineteen prime cubes above the finite scan in the written argument. -/
private theorem primeCubesNineteen (p r : ℕ)
    (hp : p ∈ [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157,
      163, 181, 193, 199, 211, 223, 229, 241]) (hr : r < p ^ 3) :
    ∃ x y z : ℕ, x < p ^ 3 ∧ y < p ^ 3 ∧ z < p ^ 3 ∧
      (∃ t : ℕ, x + y + z = t ^ 3) ∧ (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ 3 = r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeCube61 r hr
  · exact primeCube67 r hr
  · exact primeCube73 r hr
  · exact primeCube79 r hr
  · exact primeCube97 r hr
  · exact primeCube103 r hr
  · exact primeCube109 r hr
  · exact primeCube127 r hr
  · exact primeCube139 r hr
  · exact primeCube151 r hr
  · exact primeCube157 r hr
  · exact primeCube163 r hr
  · exact primeCube181 r hr
  · exact primeCube193 r hr
  · exact primeCube199 r hr
  · exact primeCube211 r hr
  · exact primeCube223 r hr
  · exact primeCube229 r hr
  · exact primeCube241 r hr

/-- Prime moduli whose prime is one modulo three. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 3 = 1 → ∀ r : ℕ, r < p →
  ∃ x y z : ℕ, x < p ∧ y < p ∧ z < p ∧
    (∃ t : ℕ, x + y + z = t ^ 3) ∧
    (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p = r

/-- The higher prime powers for the same primes, excluding the certified cubes. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → p % 3 = 1 → 2 ≤ a →
  (a ≠ 3 ∨ p ∉ [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157,
        163, 181, 193, 199, 211, 223, 229, 241]) →
  ∀ r : ℕ, r < p ^ a →
  ∃ x y z : ℕ, x < p ^ a ∧ y < p ^ a ∧ z < p ^ a ∧
    (∃ t : ℕ, x + y + z = t ^ 3) ∧
    (x ^ 3 + 5 * y ^ 3 + 24 * z ^ 3) % p ^ a = r

theorem main : H1 → H2 → OMA.R_oeis_a273488_R1.H1 := by
  intro hprime hhigher p a hp ha hbranch r hr
  by_cases h3 : p = 3
  · subst p
    exact powerOfThree a r ha hr
  have hp0 : p % 3 ≠ 0 := by
    intro hzero
    have hdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hzero
    have hcases := (Nat.dvd_prime hp).mp hdiv
    omega
  by_cases hp1 : p % 3 = 1
  · by_cases ha1 : a = 1
    · subst a
      have hrl : r < p := by simpa only [pow_one] using hr
      simpa only [pow_one] using hprime p hp hp1 r hrl
    by_cases hk : a = 3 ∧ p ∈ [61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157,
        163, 181, 193, 199, 211, 223, 229, 241]
    · obtain ⟨rfl, hpc⟩ := hk
      exact primeCubesNineteen p r hpc hr
    · exact hhigher p a hp hp1 (by omega) (not_and_or.mp hk) r hr
  have hp2 : p % 3 = 2 := by omega
  have hsmall : p ^ a < 512 := hbranch.resolve_left (by simpa only [ne_eq, not_not] using hp2)
  exact primePowersTwoSmall p a r hp ha hp2 hsmall hr

end OMA.R_oeis_a273488_R1_H1_R1
