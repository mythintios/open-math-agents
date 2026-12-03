import OMAReductions.R_oeis_a172125_R1

namespace A172125Finite
open OMA.S_oeis_a172125

private def fast {M : Type*} [Monoid M] (a : M) : List ℕ → M
  | [] => 1
  | d::ds => a^d * fast (a*a) ds

private theorem fast_eq {M : Type*} [Monoid M] (a : M) (ds : List ℕ) :
    fast a ds = a ^ Nat.ofDigits 2 ds := by
  induction ds generalizing a with
  | nil => simp [fast, Nat.ofDigits]
  | cons d ds ih => rw [fast, Nat.ofDigits_cons, pow_add, ih, ← sq, ← pow_mul]

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ t ∈ fs, t.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp [Nat.dvd_one] at hd; exact (hq.ne_one hd).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · have eq := (Nat.dvd_prime (hp t (.head _))).mp h
      exact List.mem_cons.mpr (Or.inl (eq.resolve_left hq.ne_one))
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) h)

private abbrev Q (p : ℕ) := QuadraticAlgebra (ZMod p) (-1) 0

private def down {p q : ℕ} (h : q ∣ p) : Q p →* Q q where
  toFun z := ⟨ZMod.castHom h (ZMod q) z.re, ZMod.castHom h (ZMod q) z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_mul' x y := by
    apply QuadraticAlgebra.ext
    · change ZMod.castHom h (ZMod q) (x.re*y.re + (-1)*x.im*y.im) = _
      simp only [map_add,map_mul,map_neg,map_one,QuadraticAlgebra.re_mul]
    · change ZMod.castHom h (ZMod q) (x.re*y.im + x.im*y.re + 0*x.im*y.im) = _
      simp only [map_add,map_mul,map_zero,QuadraticAlgebra.im_mul]

private def sep {p : ℕ} (z : Q p) : Prop :=
  (z.re-1).val.Coprime p ∨ z.im.val.Coprime p

private instance {p : ℕ} (z : Q p) : Decidable (sep z) := by
  unfold sep
  infer_instance

private theorem kept {p q : ℕ} [NeZero p] [Nontrivial (ZMod q)]
    (h : q ∣ p) {x : ZMod p} (hx : x.val.Coprime p) :
    ZMod.castHom h (ZMod q) x ≠ 0 := by
  have hu := (ZMod.isUnit_iff_coprime x.val p).mpr hx
  rw [ZMod.natCast_zmod_val] at hu
  exact (hu.map (ZMod.castHom h (ZMod q))).ne_zero

private theorem sep_sound {p q : ℕ} [NeZero p] [Nontrivial (ZMod q)]
    (h : q ∣ p) {z : Q p} (hz : sep z) : down h z ≠ 1 := by
  intro he
  rcases hz with hr | hi
  · have hh : ZMod.castHom h (ZMod q) z.re = 1 :=
      congrArg QuadraticAlgebra.re he
    exact kept h hr (by rw [map_sub,map_one,hh,sub_self])
  · exact kept h hi (congrArg QuadraticAlgebra.im he)

private theorem quadPrime {p : ℕ} (hp : 2 ≤ p) (x : Q p)
    (one : x^(p+1) = 1) (less : ∀ r : ℕ, r.Prime → r ∣ p+1 → sep (x^((p+1)/r))) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
  intro q hq hroot hd
  have : Fact (1 < q) := ⟨by omega⟩
  have : NeZero q := ⟨by omega⟩
  let e := QuadraticAlgebra.equivProd (-1 : ZMod q) 0
  have : Finite (Q q) := Finite.of_equiv _ e.symm
  have ho : orderOf (down hd x) = p+1 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · rw [← map_pow,one,map_one]
    · intro r hr hrp
      rw [← map_pow]
      exact sep_sound hd (less r hr hrp)
  have hc : Nat.card (Q q) = q*q := by
    rw [Nat.card_congr e,Nat.card_prod, Nat.card_eq_fintype_card,ZMod.card]
  have bound : p+1 ≤ q*q := by
    rw [← ho,← hc]
    exact orderOf_le_card
  have small : q*q ≤ p := (Nat.mul_le_mul hroot hroot).trans (Nat.sqrt_le _)
  omega

private theorem certificate {p : ℕ} (a : Q p) (fs : List ℕ) (e : ℕ) (hp : 2 ≤ p)
    (fac : p+1 ∣ fs.prod ^ e) (hf : ∀ t ∈ fs, t.Prime)
    (one : fast a (Nat.digits 2 (p+1)) = 1)
    (rest : ∀ t ∈ fs, sep (fast a (Nat.digits 2 ((p+1)/t)))) : p.Prime := by
  apply quadPrime hp a
  · simpa only [fast_eq,Nat.ofDigits_digits] using one
  · intro r hr hrp
    have hmem := factor_mem hr fs hf (hr.dvd_of_dvd_pow (hrp.trans fac))
    simpa only [fast_eq,Nat.ofDigits_digits] using rest r hmem

private theorem prim2 : Nat.Prime 2 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3 : Nat.Prime 3 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5 : Nat.Prime 5 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7 : Nat.Prime 7 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim11 : Nat.Prime 11 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim13 : Nat.Prime 13 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim17 : Nat.Prime 17 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim19 : Nat.Prime 19 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim23 : Nat.Prime 23 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim29 : Nat.Prime 29 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim31 : Nat.Prime 31 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim37 : Nat.Prime 37 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim41 : Nat.Prime 41 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim43 : Nat.Prime 43 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim47 : Nat.Prime 47 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim53 : Nat.Prime 53 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim59 : Nat.Prime 59 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim61 : Nat.Prime 61 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim67 : Nat.Prime 67 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim71 : Nat.Prime 71 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim73 : Nat.Prime 73 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim79 : Nat.Prime 79 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim83 : Nat.Prime 83 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim89 : Nat.Prime 89 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim97 : Nat.Prime 97 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim109 : Nat.Prime 109 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim131 : Nat.Prime 131 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim181 : Nat.Prime 181 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim239 : Nat.Prime 239 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim271 : Nat.Prime 271 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim379 : Nat.Prime 379 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim461 : Nat.Prime 461 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim503 : Nat.Prime 503 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim701 : Nat.Prime 701 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim811 : Nat.Prime 811 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim991 : Nat.Prime 991 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1259 : Nat.Prime 1259 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1559 : Nat.Prime 1559 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1721 : Nat.Prime 1721 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2069 : Nat.Prime 2069 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2161 : Nat.Prime 2161 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2549 : Nat.Prime 2549 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2861 : Nat.Prime 2861 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3079 : Nat.Prime 3079 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3191 : Nat.Prime 3191 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3539 : Nat.Prime 3539 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4159 : Nat.Prime 4159 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4289 : Nat.Prime 4289 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4421 : Nat.Prime 4421 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4969 : Nat.Prime 4969 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5813 : Nat.Prime 5813 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5851 : Nat.Prime 5851 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim6971 : Nat.Prime 6971 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7309 : Nat.Prime 7309 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7481 : Nat.Prime 7481 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim8009 : Nat.Prime 8009 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim8741 : Nat.Prime 8741 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim8929 : Nat.Prime 8929 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim9311 : Nat.Prime 9311 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim10099 : Nat.Prime 10099 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim12143 : Nat.Prime 12143 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim13799 : Nat.Prime 13799 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim42839 : Nat.Prime 42839 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim54833 : Nat.Prime 54833 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim68879 : Nat.Prime 68879 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim110543 : Nat.Prime 110543 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim195053 : Nat.Prime 195053 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim205319 : Nat.Prime 205319 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim262079 : Nat.Prime 262079 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim342929 : Nat.Prime 342929 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim438899 : Nat.Prime 438899 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim657719 : Nat.Prime 657719 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim941093 : Nat.Prime 941093 := Nat.prime_def_minFac.mpr (by decide +kernel)
set_option maxRecDepth 8192 in
private theorem prim3916439 : Nat.Prime 3916439 := by
  apply certificate (⟨3313909,903794⟩ : Q 3916439) [2,3,5,11,23,43] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim6497399 : Nat.Prime 6497399 := by
  apply certificate (⟨3687712,2634081⟩ : Q 6497399) [2,3,5,7,13,17] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim30791399 : Nat.Prime 30791399 := by
  apply certificate (⟨17505769,29540987⟩ : Q 30791399) [2,3,5,19,37,73] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim46308023 : Nat.Prime 46308023 := by
  apply certificate (⟨9261604,18523210⟩ : Q 46308023) [2,3,7,41,83] 5 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim73188023 : Nat.Prime 73188023 := by
  apply certificate (⟨51662133,60272490⟩ : Q 73188023) [2,3,7,13,23,31,47] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim76405079 : Nat.Prime 76405079 := by
  apply certificate (⟨31460914,49438581⟩ : Q 76405079) [2,3,5,19,23,31,47] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim86694719 : Nat.Prime 86694719 := by
  apply certificate (⟨56096582,50996894⟩ : Q 86694719) [2,3,5,7,19,97] 6 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim968330879 : Nat.Prime 968330879 := by
  apply certificate (⟨654277620,52342210⟩ : Q 968330879) [2,3,5,11,17,29,31] 7 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim1562389079 : Nat.Prime 1562389079 := by
  apply certificate (⟨461032842,384194036⟩ : Q 1562389079) [2,3,5,7,17,23,67,71] 3 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim3484127519 : Nat.Prime 3484127519 := by
  apply certificate (⟨1608058854,1072039237⟩ : Q 3484127519) [2,3,5,41,79,83] 5 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim1515397403519 : Nat.Prime 1515397403519 := by
  apply certificate (⟨459926060211,1297227349316⟩ : Q 1515397403519) [2,3,5,7,11,13,19,29,53] 7 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim20925669885119 : Nat.Prime 20925669885119 := by
  apply certificate (⟨6154608789740,3692765273845⟩ : Q 20925669885119) [2,3,5,7,11,13,41,79,83] 6 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim22828003511039 : Nat.Prime 22828003511039 := by
  apply certificate (⟨8686762398005,16161418414895⟩ : Q 22828003511039) [2,3,5,7,13,41,79,83] 8 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim47747057117759 : Nat.Prime 47747057117759 := by
  apply certificate (⟨19999710717249,30269832436919⟩ : Q 47747057117759) [2,3,5,7,11,13,23,29,31,89] 6 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim77285267579519 : Nat.Prime 77285267579519 := by
  apply certificate (⟨28275097894945,22620078315957⟩ : Q 77285267579519) [2,3,5,7,11,13,17,19,29,53] 7 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim257256702743039 : Nat.Prime 257256702743039 := by
  apply certificate (⟨218217747852071,147146829973645⟩ : Q 257256702743039) [2,3,5,7,11,13,19,37,41,43] 9 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim5339572260422399 : Nat.Prime 5339572260422399 := by
  apply certificate (⟨2902388931070000,3034128570494455⟩ : Q 5339572260422399) [2,3,5,7,11,13,17,19,37,41] 8 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim470489622136934399 : Nat.Prime 470489622136934399 := by
  apply certificate (⟨80327496462403433,252457846024696507⟩ : Q 470489622136934399) [2,3,5,7,11,13,19,23,31,47,89] 12 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim102208857800726476799 : Nat.Prime 102208857800726476799 := by
  apply certificate (⟨84118794473164268515,35275623488746306152⟩ : Q 102208857800726476799) [2,3,5,7,11,13,17,23,31,61,67,71] 11 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim483958036105479935999 : Nat.Prime 483958036105479935999 := by
  apply certificate (⟨167029764673572721273,85656289576191139115⟩ : Q 483958036105479935999) [2,3,5,7,11,13,19,37,71,73,79] 11 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim53916693990528892723199999 : Nat.Prime 53916693990528892723199999 := by
  apply certificate (⟨19712218057683811734469298,12775165709857801333140382⟩ : Q 53916693990528892723199999) [2,3,5,7,11,13,17,19,29,31,37,41] 16 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim20945473673717965747415039999 : Nat.Prime 20945473673717965747415039999 := by
  apply certificate (⟨2746947367044979114415087212,9270947363776804511150919344⟩ : Q 20945473673717965747415039999) [2,3,5,7,11,13,17,37,53,101,103,107,109] 14 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
set_option maxRecDepth 8192 in
private theorem prim9616119679400945438902492042208761893612639344198400289475059620249599999999 : Nat.Prime 9616119679400945438902492042208761893612639344198400289475059620249599999999 := by
  apply certificate (⟨539752655564602550484925698085573045727149623455744772525926537030258197931,4417449365278720873705576108016137295293250865650963796199030342537113146233⟩ : Q 9616119679400945438902492042208761893612639344198400289475059620249599999999) [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,83,89,97,101,103,107,109,113] 35 (by decide) (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(List.forall_mem_cons.mpr ⟨(Nat.prime_def_minFac.mpr (by decide +kernel)),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · decide +kernel
  · exact (List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(List.forall_mem_cons.mpr ⟨(by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
theorem finite_bound : OMA.R_oeis_a172125_R1.H1 := by
  intro n hn hmax
  interval_cases n
  · exact ⟨3,by decide,show Nat.Prime 5 from prim5⟩
  · exact ⟨2,by decide,show Nat.Prime 5 from prim5⟩
  · exact ⟨1,by decide,show Nat.Prime 2 from prim2⟩
  · exact ⟨1,by decide,show Nat.Prime 3 from prim3⟩
  · exact ⟨2,by decide,show Nat.Prime 29 from prim29⟩
  · exact ⟨1,by decide,show Nat.Prime 5 from prim5⟩
  · exact ⟨3,by decide,show Nat.Prime 503 from prim503⟩
  · exact ⟨1,by decide,show Nat.Prime 7 from prim7⟩
  · exact ⟨2,by decide,show Nat.Prime 89 from prim89⟩
  · exact ⟨2,by decide,show Nat.Prime 109 from prim109⟩
  · exact ⟨2,by decide,show Nat.Prime 131 from prim131⟩
  · exact ⟨1,by decide,show Nat.Prime 11 from prim11⟩
  · exact ⟨2,by decide,show Nat.Prime 181 from prim181⟩
  · exact ⟨1,by decide,show Nat.Prime 13 from prim13⟩
  · exact ⟨2,by decide,show Nat.Prime 239 from prim239⟩
  · exact ⟨2,by decide,show Nat.Prime 271 from prim271⟩
  · exact ⟨3,by decide,show Nat.Prime 5813 from prim5813⟩
  · exact ⟨1,by decide,show Nat.Prime 17 from prim17⟩
  · exact ⟨2,by decide,show Nat.Prime 379 from prim379⟩
  · exact ⟨1,by decide,show Nat.Prime 19 from prim19⟩
  · exact ⟨2,by decide,show Nat.Prime 461 from prim461⟩
  · exact ⟨3,by decide,show Nat.Prime 12143 from prim12143⟩
  · exact ⟨3,by decide,show Nat.Prime 13799 from prim13799⟩
  · exact ⟨1,by decide,show Nat.Prime 23 from prim23⟩
  · exact ⟨17,by decide,show Nat.Prime 53916693990528892723199999 from prim53916693990528892723199999⟩
  · exact ⟨2,by decide,show Nat.Prime 701 from prim701⟩
  · exact ⟨4,by decide,show Nat.Prime 657719 from prim657719⟩
  · exact ⟨2,by decide,show Nat.Prime 811 from prim811⟩
  · exact ⟨6,by decide,show Nat.Prime 968330879 from prim968330879⟩
  · exact ⟨1,by decide,show Nat.Prime 29 from prim29⟩
  · exact ⟨2,by decide,show Nat.Prime 991 from prim991⟩
  · exact ⟨1,by decide,show Nat.Prime 31 from prim31⟩
  · exact ⟨10,by decide,show Nat.Prime 5339572260422399 from prim5339572260422399⟩
  · exact ⟨3,by decide,show Nat.Prime 42839 from prim42839⟩
  · exact ⟨2,by decide,show Nat.Prime 1259 from prim1259⟩
  · exact ⟨9,by decide,show Nat.Prime 257256702743039 from prim257256702743039⟩
  · exact ⟨3,by decide,show Nat.Prime 54833 from prim54833⟩
  · exact ⟨1,by decide,show Nat.Prime 37 from prim37⟩
  · exact ⟨2,by decide,show Nat.Prime 1559 from prim1559⟩
  · exact ⟨3,by decide,show Nat.Prime 68879 from prim68879⟩
  · exact ⟨2,by decide,show Nat.Prime 1721 from prim1721⟩
  · exact ⟨1,by decide,show Nat.Prime 41 from prim41⟩
  · exact ⟨4,by decide,show Nat.Prime 3916439 from prim3916439⟩
  · exact ⟨1,by decide,show Nat.Prime 43 from prim43⟩
  · exact ⟨2,by decide,show Nat.Prime 2069 from prim2069⟩
  · exact ⟨2,by decide,show Nat.Prime 2161 from prim2161⟩
  · exact ⟨3,by decide,show Nat.Prime 110543 from prim110543⟩
  · exact ⟨1,by decide,show Nat.Prime 47 from prim47⟩
  · exact ⟨4,by decide,show Nat.Prime 6497399 from prim6497399⟩
  · exact ⟨2,by decide,show Nat.Prime 2549 from prim2549⟩
  · exact ⟨8,by decide,show Nat.Prime 77285267579519 from prim77285267579519⟩
  · exact ⟨7,by decide,show Nat.Prime 1515397403519 from prim1515397403519⟩
  · exact ⟨2,by decide,show Nat.Prime 2861 from prim2861⟩
  · exact ⟨1,by decide,show Nat.Prime 53 from prim53⟩
  · exact ⟨2,by decide,show Nat.Prime 3079 from prim3079⟩
  · exact ⟨2,by decide,show Nat.Prime 3191 from prim3191⟩
  · exact ⟨3,by decide,show Nat.Prime 195053 from prim195053⟩
  · exact ⟨3,by decide,show Nat.Prime 205319 from prim205319⟩
  · exact ⟨2,by decide,show Nat.Prime 3539 from prim3539⟩
  · exact ⟨1,by decide,show Nat.Prime 59 from prim59⟩
  · exact ⟨11,by decide,show Nat.Prime 102208857800726476799 from prim102208857800726476799⟩
  · exact ⟨1,by decide,show Nat.Prime 61 from prim61⟩
  · exact ⟨3,by decide,show Nat.Prime 262079 from prim262079⟩
  · exact ⟨2,by decide,show Nat.Prime 4159 from prim4159⟩
  · exact ⟨2,by decide,show Nat.Prime 4289 from prim4289⟩
  · exact ⟨2,by decide,show Nat.Prime 4421 from prim4421⟩
  · exact ⟨5,by decide,show Nat.Prime 1562389079 from prim1562389079⟩
  · exact ⟨1,by decide,show Nat.Prime 67 from prim67⟩
  · exact ⟨3,by decide,show Nat.Prime 342929 from prim342929⟩
  · exact ⟨2,by decide,show Nat.Prime 4969 from prim4969⟩
  · exact ⟨11,by decide,show Nat.Prime 483958036105479935999 from prim483958036105479935999⟩
  · exact ⟨1,by decide,show Nat.Prime 71 from prim71⟩
  · exact ⟨4,by decide,show Nat.Prime 30791399 from prim30791399⟩
  · exact ⟨1,by decide,show Nat.Prime 73 from prim73⟩
  · exact ⟨3,by decide,show Nat.Prime 438899 from prim438899⟩
  · exact ⟨2,by decide,show Nat.Prime 5851 from prim5851⟩
  · exact ⟨7,by decide,show Nat.Prime 20925669885119 from prim20925669885119⟩
  · exact ⟨7,by decide,show Nat.Prime 22828003511039 from prim22828003511039⟩
  · exact ⟨5,by decide,show Nat.Prime 3484127519 from prim3484127519⟩
  · exact ⟨1,by decide,show Nat.Prime 79 from prim79⟩
  · exact ⟨4,by decide,show Nat.Prime 46308023 from prim46308023⟩
  · exact ⟨38,by decide,show Nat.Prime 9616119679400945438902492042208761893612639344198400289475059620249599999999 from prim9616119679400945438902492042208761893612639344198400289475059620249599999999⟩
  · exact ⟨2,by decide,show Nat.Prime 6971 from prim6971⟩
  · exact ⟨1,by decide,show Nat.Prime 83 from prim83⟩
  · exact ⟨2,by decide,show Nat.Prime 7309 from prim7309⟩
  · exact ⟨2,by decide,show Nat.Prime 7481 from prim7481⟩
  · exact ⟨7,by decide,show Nat.Prime 47747057117759 from prim47747057117759⟩
  · exact ⟨9,by decide,show Nat.Prime 470489622136934399 from prim470489622136934399⟩
  · exact ⟨2,by decide,show Nat.Prime 8009 from prim8009⟩
  · exact ⟨1,by decide,show Nat.Prime 89 from prim89⟩
  · exact ⟨4,by decide,show Nat.Prime 73188023 from prim73188023⟩
  · exact ⟨4,by decide,show Nat.Prime 76405079 from prim76405079⟩
  · exact ⟨2,by decide,show Nat.Prime 8741 from prim8741⟩
  · exact ⟨2,by decide,show Nat.Prime 8929 from prim8929⟩
  · exact ⟨4,by decide,show Nat.Prime 86694719 from prim86694719⟩
  · exact ⟨2,by decide,show Nat.Prime 9311 from prim9311⟩
  · exact ⟨3,by decide,show Nat.Prime 941093 from prim941093⟩
  · exact ⟨1,by decide,show Nat.Prime 97 from prim97⟩
  · exact ⟨14,by decide,show Nat.Prime 20945473673717965747415039999 from prim20945473673717965747415039999⟩
  · exact ⟨2,by decide,show Nat.Prime 10099 from prim10099⟩
end A172125Finite

theorem OMA.solution : OMA.R_oeis_a172125_R1.H1 := A172125Finite.finite_bound
