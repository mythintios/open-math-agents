import OMAReductions.R_oeis_a178916_R1

namespace A178916Finite

private def fast {M : Type*} [Monoid M] (a : M) : List ℕ → M
  | [] => 1
  | d::ds => a^d * fast (a*a) ds

private theorem fast_eq {M : Type*} [Monoid M] (a : M) (ds : List ℕ) :
    fast a ds = a ^ Nat.ofDigits 2 ds := by
  induction ds generalizing a with
  | nil => simp [fast, Nat.ofDigits]
  | cons d ds ih => rw [fast, Nat.ofDigits_cons, pow_add, ih, ← sq, ← pow_mul]

private theorem full {p a e : ℕ} (h : fast (a : ZMod p) (Nat.digits 2 e) = 1) :
    (a : ZMod p)^e = 1 := by simpa only [fast_eq,Nat.ofDigits_digits] using h

private theorem short {p a e : ℕ} (h : fast (a : ZMod p) (Nat.digits 2 e) ≠ 1) :
    (a : ZMod p)^e ≠ 1 := by simpa only [fast_eq,Nat.ofDigits_digits] using h

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hp : ∀ t ∈ fs, t.Prime) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => simp [Nat.dvd_one] at hd; exact (hq.ne_one hd).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp hd with h | h
    · have eq := (Nat.dvd_prime (hp t (.head _))).mp h
      exact List.mem_cons.mpr (Or.inl (eq.resolve_left hq.ne_one))
    · exact List.mem_cons_of_mem _ (ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) h)

private theorem lucas {p a : ℕ} (fs : List ℕ) (hprod : fs.prod = p-1)
    (hp : ∀ t ∈ fs, t.Prime) (hfull : (a : ZMod p)^(p-1) = 1)
    (hs : ∀ t ∈ fs, (a : ZMod p)^((p-1)/t) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hfull
  intro q hq hd
  exact hs q (factor_mem hq fs hp (hprod.symm ▸ hd))

private theorem log_lower {n j : ℕ} (h : 2^j ≤ n^8) :
    ((69*j : ℕ) : ℝ) ≤ 800 * Real.log (n : ℝ) := by
  have hr : (2:ℝ)^j ≤ (n:ℝ)^8 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^j) hr
  rw [Real.log_pow,Real.log_pow] at hl
  have h2 : (69/100:ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hj := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) j)
  have hh := hj.trans hl
  norm_num at hh
  push_cast
  linarith only [hh]

private def Conclusion (n k : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ k*n.factorial+1 ≤ p ∧
  (p : ℝ) ≤ k*n.factorial + 3*n*Real.log n^2

private theorem hit {n k p j : ℕ} (hp : p.Prime) (lo : k*n.factorial+1 ≤ p)
    (hi : 640000*p ≤ 640000*(k*n.factorial) + 3*n*(69*j)^2)
    (hl : ((69*j : ℕ) : ℝ) ≤ 800 * Real.log (n:ℝ)) : Conclusion n k := by
  refine ⟨p,hp,lo,?_⟩
  have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ (69*j : ℕ) by positivity) hl 2
  have hm := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 3*n by positivity)
  have hr : (640000:ℝ)*p ≤ 640000*(k*(n.factorial:ℝ)) + 3*n*((69*j:ℕ):ℝ)^2 := by exact_mod_cast hi
  nlinarith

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
private theorem prim61 : Nat.Prime 61 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim67 : Nat.Prime 67 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim71 : Nat.Prime 71 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim73 : Nat.Prime 73 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim83 : Nat.Prime 83 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim89 : Nat.Prime 89 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim97 : Nat.Prime 97 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim101 : Nat.Prime 101 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim103 : Nat.Prime 103 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim107 : Nat.Prime 107 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim127 : Nat.Prime 127 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim131 : Nat.Prime 131 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim137 : Nat.Prime 137 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim149 : Nat.Prime 149 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim157 : Nat.Prime 157 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim163 : Nat.Prime 163 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim167 : Nat.Prime 167 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim173 : Nat.Prime 173 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim197 : Nat.Prime 197 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim241 : Nat.Prime 241 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim251 : Nat.Prime 251 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim257 : Nat.Prime 257 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim269 : Nat.Prime 269 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim317 : Nat.Prime 317 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim331 : Nat.Prime 331 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim349 : Nat.Prime 349 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim367 : Nat.Prime 367 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim397 : Nat.Prime 397 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim433 : Nat.Prime 433 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim457 : Nat.Prime 457 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim479 : Nat.Prime 479 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim487 : Nat.Prime 487 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim571 : Nat.Prime 571 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim601 : Nat.Prime 601 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim613 : Nat.Prime 613 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim643 : Nat.Prime 643 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim653 : Nat.Prime 653 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim683 : Nat.Prime 683 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim727 : Nat.Prime 727 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim757 : Nat.Prime 757 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim827 : Nat.Prime 827 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim877 : Nat.Prime 877 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim881 : Nat.Prime 881 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim947 : Nat.Prime 947 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1021 : Nat.Prime 1021 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1433 : Nat.Prime 1433 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1447 : Nat.Prime 1447 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1609 : Nat.Prime 1609 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1667 : Nat.Prime 1667 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1699 : Nat.Prime 1699 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1933 : Nat.Prime 1933 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1973 : Nat.Prime 1973 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim1979 : Nat.Prime 1979 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2161 : Nat.Prime 2161 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2213 : Nat.Prime 2213 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2647 : Nat.Prime 2647 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim2887 : Nat.Prime 2887 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3061 : Nat.Prime 3061 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3299 : Nat.Prime 3299 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3391 : Nat.Prime 3391 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim3607 : Nat.Prime 3607 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4327 : Nat.Prime 4327 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4337 : Nat.Prime 4337 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4349 : Nat.Prime 4349 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim4561 : Nat.Prime 4561 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5051 : Nat.Prime 5051 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5281 : Nat.Prime 5281 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim5503 : Nat.Prime 5503 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7489 : Nat.Prime 7489 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7561 : Nat.Prime 7561 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim7681 : Nat.Prime 7681 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim10091 : Nat.Prime 10091 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim12239 : Nat.Prime 12239 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim12473 : Nat.Prime 12473 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim12893 : Nat.Prime 12893 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim14197 : Nat.Prime 14197 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim14813 : Nat.Prime 14813 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim15121 : Nat.Prime 15121 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim19157 : Nat.Prime 19157 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim20161 : Nat.Prime 20161 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim22079 : Nat.Prime 22079 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim25219 : Nat.Prime 25219 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim26489 : Nat.Prime 26489 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim29131 : Nat.Prime 29131 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim30241 : Nat.Prime 30241 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim30491 : Nat.Prime 30491 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim32257 : Nat.Prime 32257 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim34057 : Nat.Prime 34057 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim34457 : Nat.Prime 34457 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim35281 : Nat.Prime 35281 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim36299 : Nat.Prime 36299 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim40343 : Nat.Prime 40343 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim56509 : Nat.Prime 56509 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim67843 : Nat.Prime 67843 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim71153 : Nat.Prime 71153 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim80651 : Nat.Prime 80651 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim91373 : Nat.Prime 91373 := Nat.prime_def_minFac.mpr (by decide +kernel)
private theorem prim102881 : Nat.Prime 102881 := by
  apply lucas (a:=3) [2,2,2,2,2,5,643] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim643,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim120977 : Nat.Prime 120977 := by
  apply lucas (a:=3) [2,2,2,2,7561] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7561,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim151201 : Nat.Prime 151201 := by
  apply lucas (a:=17) [2,2,2,2,2,3,3,3,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim152767 : Nat.Prime 152767 := by
  apply lucas (a:=3) [2,3,3,3,3,23,41] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim23,(List.forall_mem_cons.mpr ⟨prim41,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim159707 : Nat.Prime 159707 := by
  apply lucas (a:=2) [2,47,1699] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim47,(List.forall_mem_cons.mpr ⟨prim1699,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim161281 : Nat.Prime 161281 := by
  apply lucas (a:=23) [2,2,2,2,2,2,2,2,2,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim182747 : Nat.Prime 182747 := by
  apply lucas (a:=2) [2,91373] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim91373,(by simp)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)
private theorem prim201611 : Nat.Prime 201611 := by
  apply lucas (a:=2) [2,5,20161] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim20161,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim205763 : Nat.Prime 205763 := by
  apply lucas (a:=2) [2,102881] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim102881,(by simp)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)
private theorem prim211681 : Nat.Prime 211681 := by
  apply lucas (a:=13) [2,2,2,2,2,3,3,3,5,7,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim241921 : Nat.Prime 241921 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,2,3,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim259201 : Nat.Prime 259201 := by
  apply lucas (a:=14) [2,2,2,2,2,2,2,3,3,3,3,5,5] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim282241 : Nat.Prime 282241 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,3,3,5,7,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim322571 : Nat.Prime 322571 := by
  apply lucas (a:=2) [2,5,32257] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim32257,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim362897 : Nat.Prime 362897 := by
  apply lucas (a:=3) [2,2,2,2,37,613] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim37,(List.forall_mem_cons.mpr ⟨prim613,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim363541 : Nat.Prime 363541 := by
  apply lucas (a:=2) [2,2,3,5,73,83] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim73,(List.forall_mem_cons.mpr ⟨prim83,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim364687 : Nat.Prime 364687 := by
  apply lucas (a:=5) [2,3,7,19,457] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim457,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim373199 : Nat.Prime 373199 := by
  apply lucas (a:=7) [2,7,19,23,61] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim23,(List.forall_mem_cons.mpr ⟨prim61,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim411527 : Nat.Prime 411527 := by
  apply lucas (a:=5) [2,205763] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim205763,(by simp)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)
private theorem prim541507 : Nat.Prime 541507 := by
  apply lucas (a:=5) [2,3,7,12893] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim12893,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim565603 : Nat.Prime 565603 := by
  apply lucas (a:=2) [2,3,107,881] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim107,(List.forall_mem_cons.mpr ⟨prim881,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim574687 : Nat.Prime 574687 := by
  apply lucas (a:=3) [2,3,3,7,4561] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim4561,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim578827 : Nat.Prime 578827 := by
  apply lucas (a:=2) [2,3,3,3,3,3,3,397] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim397,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim595201 : Nat.Prime 595201 := by
  apply lucas (a:=7) [2,2,2,2,2,2,2,2,3,5,5,31] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim31,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim629843 : Nat.Prime 629843 := by
  apply lucas (a:=5) [2,41,7681] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim41,(List.forall_mem_cons.mpr ⟨prim7681,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim725789 : Nat.Prime 725789 := by
  apply lucas (a:=2) [2,2,7,7,7,23,23] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim23,(List.forall_mem_cons.mpr ⟨prim23,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim921157 : Nat.Prime 921157 := by
  apply lucas (a:=2) [2,2,3,29,2647] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim29,(List.forall_mem_cons.mpr ⟨prim2647,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim1088641 : Nat.Prime 1088641 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,3,3,3,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1147711 : Nat.Prime 1147711 := by
  apply lucas (a:=13) [2,3,5,67,571] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim67,(List.forall_mem_cons.mpr ⟨prim571,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim1280623 : Nat.Prime 1280623 := by
  apply lucas (a:=11) [2,3,7,30491] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim30491,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim1451521 : Nat.Prime 1451521 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,2,3,3,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1814413 : Nat.Prime 1814413 := by
  apply lucas (a:=2) [2,2,3,151201] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim151201,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim2177281 : Nat.Prime 2177281 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,3,3,3,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim2268001 : Nat.Prime 2268001 := by
  apply lucas (a:=11) [2,2,2,2,2,3,3,3,3,5,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim2540173 : Nat.Prime 2540173 := by
  apply lucas (a:=2) [2,2,3,211681] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim211681,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim2575933 : Nat.Prime 2575933 := by
  apply lucas (a:=2) [2,2,3,97,2213] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim97,(List.forall_mem_cons.mpr ⟨prim2213,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim2903041 : Nat.Prime 2903041 := by
  apply lucas (a:=19) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3265949 : Nat.Prime 3265949 := by
  apply lucas (a:=2) [2,2,7,7,19,877] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim877,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3423751 : Nat.Prime 3423751 := by
  apply lucas (a:=6) [2,3,5,5,5,5,11,83] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim83,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3628811 : Nat.Prime 3628811 := by
  apply lucas (a:=2) [2,5,19,71,269] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim71,(List.forall_mem_cons.mpr ⟨prim269,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim4494097 : Nat.Prime 4494097 := by
  apply lucas (a:=7) [2,2,2,2,3,3,3,101,103] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim101,(List.forall_mem_cons.mpr ⟨prim103,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim5238293 : Nat.Prime 5238293 := by
  apply lucas (a:=2) [2,2,107,12239] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim107,(List.forall_mem_cons.mpr ⟨prim12239,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim5656031 : Nat.Prime 5656031 := by
  apply lucas (a:=17) [2,5,565603] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim565603,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim5702401 : Nat.Prime 5702401 := by
  apply lucas (a:=7) [2,2,2,2,2,2,2,2,3,3,3,3,5,5,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim6652801 : Nat.Prime 6652801 := by
  apply lucas (a:=31) [2,2,2,2,2,2,2,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim6944387 : Nat.Prime 6944387 := by
  apply lucas (a:=7) [2,19,182747] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim182747,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim7257629 : Nat.Prime 7257629 := by
  apply lucas (a:=2) [2,2,7,259201] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim259201,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim7484401 : Nat.Prime 7484401 := by
  apply lucas (a:=23) [2,2,2,2,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim9211571 : Nat.Prime 9211571 := by
  apply lucas (a:=2) [2,5,921157] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim921157,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim10886401 : Nat.Prime 10886401 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim14515213 : Nat.Prime 14515213 := by
  apply lucas (a:=5) [2,2,3,17,71153] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim71153,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim18144001 : Nat.Prime 18144001 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,3,3,3,3,5,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim20542507 : Nat.Prime 20542507 := by
  apply lucas (a:=5) [2,3,3423751] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3423751,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim21772811 : Nat.Prime 21772811 := by
  apply lucas (a:=2) [2,5,2177281] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim2177281,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim25401611 : Nat.Prime 25401611 := by
  apply lucas (a:=2) [2,5,13,37,5281] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim13,(List.forall_mem_cons.mpr ⟨prim37,(List.forall_mem_cons.mpr ⟨prim5281,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim29030401 : Nat.Prime 29030401 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim29937601 : Nat.Prime 29937601 := by
  apply lucas (a:=13) [2,2,2,2,2,2,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim32659201 : Nat.Prime 32659201 := by
  apply lucas (a:=29) [2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,7] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim36288017 : Nat.Prime 36288017 := by
  apply lucas (a:=3) [2,2,2,2,2268001] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2268001,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim39916801 : Nat.Prime 39916801 := by
  apply lucas (a:=26) [2,2,2,2,2,2,2,2,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim54418409 : Nat.Prime 54418409 := by
  apply lucas (a:=3) [2,2,2,11,653,947] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim653,(List.forall_mem_cons.mpr ⟨prim947,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim79833613 : Nat.Prime 79833613 := by
  apply lucas (a:=2) [2,2,3,6652801] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim6652801,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim107775361 : Nat.Prime 107775361 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,3,3,3,3,3,3,3,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim119750417 : Nat.Prime 119750417 := by
  apply lucas (a:=3) [2,2,2,2,7484401] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7484401,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim134223697 : Nat.Prime 134223697 := by
  apply lucas (a:=5) [2,2,2,2,3,3,3,157,1979] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim157,(List.forall_mem_cons.mpr ⟨prim1979,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim157475237 : Nat.Prime 157475237 := by
  apply lucas (a:=2) [2,2,83,331,1433] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim83,(List.forall_mem_cons.mpr ⟨prim331,(List.forall_mem_cons.mpr ⟨prim1433,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim159667229 : Nat.Prime 159667229 := by
  apply lucas (a:=2) [2,2,7,5702401] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim5702401,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim171072001 : Nat.Prime 171072001 := by
  apply lucas (a:=37) [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,5,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim199584001 : Nat.Prime 199584001 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,3,3,3,3,5,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim239500847 : Nat.Prime 239500847 := by
  apply lucas (a:=5) [2,13,9211571] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim13,(List.forall_mem_cons.mpr ⟨prim9211571,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim279417613 : Nat.Prime 279417613 := by
  apply lucas (a:=5) [2,2,3,43,541507] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim43,(List.forall_mem_cons.mpr ⟨prim541507,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim319334401 : Nat.Prime 319334401 := by
  apply lucas (a:=38) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim359251213 : Nat.Prime 359251213 := by
  apply lucas (a:=2) [2,2,3,29937601] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim29937601,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim399168019 : Nat.Prime 399168019 := by
  apply lucas (a:=10) [2,3,3,61,363541] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim61,(List.forall_mem_cons.mpr ⟨prim363541,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim439084817 : Nat.Prime 439084817 := by
  apply lucas (a:=3) [2,2,2,2,1933,14197] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim1933,(List.forall_mem_cons.mpr ⟨prim14197,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim479001629 : Nat.Prime 479001629 := by
  apply lucas (a:=2) [2,2,7,19,47,19157] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim47,(List.forall_mem_cons.mpr ⟨prim19157,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim490159067 : Nat.Prime 490159067 := by
  apply lucas (a:=2) [2,4337,56509] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim4337,(List.forall_mem_cons.mpr ⟨prim56509,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim756823381 : Nat.Prime 756823381 := by
  apply lucas (a:=6) [2,2,3,5,433,29131] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim433,(List.forall_mem_cons.mpr ⟨prim29131,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim958003201 : Nat.Prime 958003201 := by
  apply lucas (a:=19) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1437004817 : Nat.Prime 1437004817 := by
  apply lucas (a:=3) [2,2,2,2,13,37,61,3061] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim13,(List.forall_mem_cons.mpr ⟨prim37,(List.forall_mem_cons.mpr ⟨prim61,(List.forall_mem_cons.mpr ⟨prim3061,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1538440433 : Nat.Prime 1538440433 := by
  apply lucas (a:=3) [2,2,2,2,17,5656031] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim5656031,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1916006459 : Nat.Prime 1916006459 := by
  apply lucas (a:=2) [2,1667,574687] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim1667,(List.forall_mem_cons.mpr ⟨prim574687,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim2395008001 : Nat.Prime 2395008001 := by
  apply lucas (a:=34) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim2490808321 : Nat.Prime 2490808321 := by
  apply lucas (a:=43) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim2874009601 : Nat.Prime 2874009601 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3113510401 : Nat.Prime 3113510401 := by
  apply lucas (a:=41) [2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3353011229 : Nat.Prime 3353011229 := by
  apply lucas (a:=2) [2,2,7,3299,36299] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim3299,(List.forall_mem_cons.mpr ⟨prim36299,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim3832012801 : Nat.Prime 3832012801 := by
  apply lucas (a:=34) [2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim4311014441 : Nat.Prime 4311014441 := by
  apply lucas (a:=3) [2,2,2,5,107775361] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim107775361,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim4790016029 : Nat.Prime 4790016029 := by
  apply lucas (a:=2) [2,2,7,171072001] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim171072001,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim4807626353 : Nat.Prime 4807626353 := by
  apply lucas (a:=3) [2,2,2,2,43,103,67843] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim43,(List.forall_mem_cons.mpr ⟨prim103,(List.forall_mem_cons.mpr ⟨prim67843,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim5269017601 : Nat.Prime 5269017601 := by
  apply lucas (a:=29) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,11,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim5748019201 : Nat.Prime 5748019201 := by
  apply lucas (a:=13) [2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,7,11] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim6227020867 : Nat.Prime 6227020867 := by
  apply lucas (a:=2) [2,3,11,163,578827] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim163,(List.forall_mem_cons.mpr ⟨prim578827,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim12454041629 : Nat.Prime 12454041629 := by
  apply lucas (a:=2) [2,2,7,17,89,149,1973] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim89,(List.forall_mem_cons.mpr ⟨prim149,(List.forall_mem_cons.mpr ⟨prim1973,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim18681062401 : Nat.Prime 18681062401 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim24908083201 : Nat.Prime 24908083201 := by
  apply lucas (a:=19) [2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim27738547201 : Nat.Prime 27738547201 := by
  apply lucas (a:=11) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,7,7,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim31135104017 : Nat.Prime 31135104017 := by
  apply lucas (a:=3) [2,2,2,2,433,4494097] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim433,(List.forall_mem_cons.mpr ⟨prim4494097,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim31701196801 : Nat.Prime 31701196801 := by
  apply lucas (a:=11) [2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,7,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim32050842353 : Nat.Prime 32050842353 := by
  apply lucas (a:=3) [2,2,2,2,47,1609,26489] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim47,(List.forall_mem_cons.mpr ⟨prim1609,(List.forall_mem_cons.mpr ⟨prim26489,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim37362124801 : Nat.Prime 37362124801 := by
  apply lucas (a:=23) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim43589145617 : Nat.Prime 43589145617 := by
  apply lucas (a:=3) [2,2,2,2,167,479,34057] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim167,(List.forall_mem_cons.mpr ⟨prim479,(List.forall_mem_cons.mpr ⟨prim34057,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim49816166431 : Nat.Prime 49816166431 := by
  apply lucas (a:=6) [2,3,5,317,5238293] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim317,(List.forall_mem_cons.mpr ⟨prim5238293,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim56043187201 : Nat.Prime 56043187201 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,5,5,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim62270208017 : Nat.Prime 62270208017 := by
  apply lucas (a:=3) [2,2,2,2,3391,1147711] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3391,(List.forall_mem_cons.mpr ⟨prim1147711,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim68497228823 : Nat.Prime 68497228823 := by
  apply lucas (a:=5) [2,11,3113510401] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim3113510401,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim74724249631 : Nat.Prime 74724249631 := by
  apply lucas (a:=3) [2,3,5,2490808321] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim2490808321,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim80951270459 : Nat.Prime 80951270459 := by
  apply lucas (a:=2) [2,19,827,2575933] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim19,(List.forall_mem_cons.mpr ⟨prim827,(List.forall_mem_cons.mpr ⟨prim2575933,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim87178291219 : Nat.Prime 87178291219 := by
  apply lucas (a:=2) [2,3,3,89,54418409] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim89,(List.forall_mem_cons.mpr ⟨prim54418409,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim174356582419 : Nat.Prime 174356582419 := by
  apply lucas (a:=2) [2,3,3,17,131,197,22079] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim131,(List.forall_mem_cons.mpr ⟨prim197,(List.forall_mem_cons.mpr ⟨prim22079,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim261534873617 : Nat.Prime 261534873617 := by
  apply lucas (a:=3) [2,2,2,2,683,4349,5503] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim683,(List.forall_mem_cons.mpr ⟨prim4349,(List.forall_mem_cons.mpr ⟨prim5503,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim348713164829 : Nat.Prime 348713164829 := by
  apply lucas (a:=3) [2,2,7,53,571,411527] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim53,(List.forall_mem_cons.mpr ⟨prim571,(List.forall_mem_cons.mpr ⟨prim411527,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim408648240001 : Nat.Prime 408648240001 := by
  apply lucas (a:=29) [2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,5,5,7,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim435891456017 : Nat.Prime 435891456017 := by
  apply lucas (a:=3) [2,2,2,2,173,157475237] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim173,(List.forall_mem_cons.mpr ⟨prim157475237,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim523069747217 : Nat.Prime 523069747217 := by
  apply lucas (a:=3) [2,2,2,2,251,349,373199] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim251,(List.forall_mem_cons.mpr ⟨prim349,(List.forall_mem_cons.mpr ⟨prim373199,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim610248038423 : Nat.Prime 610248038423 := by
  apply lucas (a:=5) [2,11,27738547201] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim27738547201,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim697426329623 : Nat.Prime 697426329623 := by
  apply lucas (a:=5) [2,11,31701196801] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim31701196801,(by simp)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)
private theorem prim784604620831 : Nat.Prime 784604620831 := by
  apply lucas (a:=3) [2,3,5,17,1538440433] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim1538440433,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim871782912067 : Nat.Prime 871782912067 := by
  apply lucas (a:=12) [2,3,11,643,20542507] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim643,(List.forall_mem_cons.mpr ⟨prim20542507,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim958961203351 : Nat.Prime 958961203351 := by
  apply lucas (a:=3) [2,3,5,5,17,257,757,1933] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim257,(List.forall_mem_cons.mpr ⟨prim757,(List.forall_mem_cons.mpr ⟨prim1933,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1046139494419 : Nat.Prime 1046139494419 := by
  apply lucas (a:=2) [2,3,3,433,134223697] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim433,(List.forall_mem_cons.mpr ⟨prim134223697,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim1133317785601 : Nat.Prime 1133317785601 := by
  apply lucas (a:=17) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,5,7,7,11,13,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim1220496076831 : Nat.Prime 1220496076831 := by
  apply lucas (a:=13) [2,3,5,83,490159067] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim83,(List.forall_mem_cons.mpr ⟨prim490159067,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim1307674368043 : Nat.Prime 1307674368043 := by
  apply lucas (a:=5) [2,3,7,61,14813,34457] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim61,(List.forall_mem_cons.mpr ⟨prim14813,(List.forall_mem_cons.mpr ⟨prim34457,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim2615348736019 : Nat.Prime 2615348736019 := by
  apply lucas (a:=2) [2,3,3,127,7489,152767] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim127,(List.forall_mem_cons.mpr ⟨prim7489,(List.forall_mem_cons.mpr ⟨prim152767,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim3923023104041 : Nat.Prime 3923023104041 := by
  apply lucas (a:=3) [2,2,2,5,29,487,6944387] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim29,(List.forall_mem_cons.mpr ⟨prim487,(List.forall_mem_cons.mpr ⟨prim6944387,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim5230697472053 : Nat.Prime 5230697472053 := by
  apply lucas (a:=2) [2,2,13,159707,629843] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim13,(List.forall_mem_cons.mpr ⟨prim159707,(List.forall_mem_cons.mpr ⟨prim629843,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim6538371840017 : Nat.Prime 6538371840017 := by
  apply lucas (a:=3) [2,2,2,2,408648240001] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim408648240001,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim7846046208097 : Nat.Prime 7846046208097 := by
  apply lucas (a:=7) [2,2,2,2,2,3,17,4807626353] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim4807626353,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim9153720576001 : Nat.Prime 9153720576001 := by
  apply lucas (a:=29) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,5,7,7,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim10461394944001 : Nat.Prime 10461394944001 := by
  apply lucas (a:=46) [2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,5,7,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim11769069312001 : Nat.Prime 11769069312001 := by
  apply lucas (a:=19) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,5,5,5,7,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim13076743680029 : Nat.Prime 13076743680029 := by
  apply lucas (a:=2) [2,2,7,364687,1280623] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim364687,(List.forall_mem_cons.mpr ⟨prim1280623,(by simp)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)
private theorem prim14384418048001 : Nat.Prime 14384418048001 := by
  apply lucas (a:=47) [2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,5,5,5,7,7,11,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim15692092416001 : Nat.Prime 15692092416001 := by
  apply lucas (a:=19) [2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,5,5,5,7,7,11,13] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim5,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim7,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim13,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim16999766784023 : Nat.Prime 16999766784023 := by
  apply lucas (a:=5) [2,11,1021,756823381] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim11,(List.forall_mem_cons.mpr ⟨prim1021,(List.forall_mem_cons.mpr ⟨prim756823381,(by simp)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)
private theorem prim18307441152019 : Nat.Prime 18307441152019 := by
  apply lucas (a:=2) [2,3,3,137,12473,595201] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim137,(List.forall_mem_cons.mpr ⟨prim12473,(List.forall_mem_cons.mpr ⟨prim595201,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem prim19615115520037 : Nat.Prime 19615115520037 := by
  apply lucas (a:=2) [2,2,3,3,17,32050842353] (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim2,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim3,(List.forall_mem_cons.mpr ⟨prim17,(List.forall_mem_cons.mpr ⟨prim32050842353,(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
  · exact full (by decide +kernel)
  · exact (List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(List.forall_mem_cons.mpr ⟨short (by decide +kernel),(by simp)⟩)⟩)⟩)⟩)⟩)⟩)
private theorem row2 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 2) : Conclusion 2 k := by
  have hl := log_lower (n:=2) (j:=8) (by decide)
  interval_cases k
  · exact hit prim3 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim5 (by decide +kernel) (by decide +kernel) hl
private theorem row3 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 3) : Conclusion 3 k := by
  have hl := log_lower (n:=3) (j:=12) (by decide)
  interval_cases k
  · exact hit prim7 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim13 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim19 (by decide +kernel) (by decide +kernel) hl
private theorem row4 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 4) : Conclusion 4 k := by
  have hl := log_lower (n:=4) (j:=16) (by decide)
  interval_cases k
  · exact hit prim29 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim53 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim73 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim97 (by decide +kernel) (by decide +kernel) hl
private theorem row5 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 5) : Conclusion 5 k := by
  have hl := log_lower (n:=5) (j:=18) (by decide)
  interval_cases k
  · exact hit prim127 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim241 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim367 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim487 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim601 (by decide +kernel) (by decide +kernel) hl
private theorem row6 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 6) : Conclusion 6 k := by
  have hl := log_lower (n:=6) (j:=20) (by decide)
  interval_cases k
  · exact hit prim727 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1447 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2161 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2887 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim3607 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim4327 (by decide +kernel) (by decide +kernel) hl
private theorem row7 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 7) : Conclusion 7 k := by
  have hl := log_lower (n:=7) (j:=22) (by decide)
  interval_cases k
  · exact hit prim5051 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim10091 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim15121 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim20161 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim25219 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim30241 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim35281 (by decide +kernel) (by decide +kernel) hl
private theorem row8 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 8) : Conclusion 8 k := by
  have hl := log_lower (n:=8) (j:=24) (by decide)
  interval_cases k
  · exact hit prim40343 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim80651 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim120977 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim161281 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim201611 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim241921 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim282241 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim322571 (by decide +kernel) (by decide +kernel) hl
private theorem row9 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 9) : Conclusion 9 k := by
  have hl := log_lower (n:=9) (j:=25) (by decide)
  interval_cases k
  · exact hit prim362897 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim725789 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1088641 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1451521 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1814413 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2177281 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2540173 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2903041 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim3265949 (by decide +kernel) (by decide +kernel) hl
private theorem row10 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 10) : Conclusion 10 k := by
  have hl := log_lower (n:=10) (j:=26) (by decide)
  interval_cases k
  · exact hit prim3628811 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim7257629 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim10886401 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim14515213 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim18144001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim21772811 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim25401611 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim29030401 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim32659201 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim36288017 (by decide +kernel) (by decide +kernel) hl
private theorem row11 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 11) : Conclusion 11 k := by
  have hl := log_lower (n:=11) (j:=27) (by decide)
  interval_cases k
  · exact hit prim39916801 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim79833613 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim119750417 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim159667229 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim199584001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim239500847 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim279417613 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim319334401 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim359251213 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim399168019 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim439084817 (by decide +kernel) (by decide +kernel) hl
private theorem row12 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 12) : Conclusion 12 k := by
  have hl := log_lower (n:=12) (j:=28) (by decide)
  interval_cases k
  · exact hit prim479001629 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim958003201 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1437004817 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1916006459 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2395008001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2874009601 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim3353011229 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim3832012801 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim4311014441 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim4790016029 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim5269017601 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim5748019201 (by decide +kernel) (by decide +kernel) hl
private theorem row13 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 13) : Conclusion 13 k := by
  have hl := log_lower (n:=13) (j:=29) (by decide)
  interval_cases k
  · exact hit prim6227020867 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim12454041629 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim18681062401 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim24908083201 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim31135104017 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim37362124801 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim43589145617 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim49816166431 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim56043187201 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim62270208017 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim68497228823 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim74724249631 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim80951270459 (by decide +kernel) (by decide +kernel) hl
private theorem row14 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 14) : Conclusion 14 k := by
  have hl := log_lower (n:=14) (j:=30) (by decide)
  interval_cases k
  · exact hit prim87178291219 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim174356582419 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim261534873617 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim348713164829 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim435891456017 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim523069747217 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim610248038423 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim697426329623 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim784604620831 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim871782912067 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim958961203351 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1046139494419 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1133317785601 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim1220496076831 (by decide +kernel) (by decide +kernel) hl
private theorem row15 (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 15) : Conclusion 15 k := by
  have hl := log_lower (n:=15) (j:=31) (by decide)
  interval_cases k
  · exact hit prim1307674368043 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim2615348736019 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim3923023104041 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim5230697472053 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim6538371840017 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim7846046208097 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim9153720576001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim10461394944001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim11769069312001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim13076743680029 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim14384418048001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim15692092416001 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim16999766784023 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim18307441152019 (by decide +kernel) (by decide +kernel) hl
  · exact hit prim19615115520037 (by decide +kernel) (by decide +kernel) hl
theorem finite_bound : OMA.R_oeis_a178916_R1.H1 := by
  intro n hn hmax k hk hkn
  interval_cases n
  · exact row2 k hk hkn
  · exact row3 k hk hkn
  · exact row4 k hk hkn
  · exact row5 k hk hkn
  · exact row6 k hk hkn
  · exact row7 k hk hkn
  · exact row8 k hk hkn
  · exact row9 k hk hkn
  · exact row10 k hk hkn
  · exact row11 k hk hkn
  · exact row12 k hk hkn
  · exact row13 k hk hkn
  · exact row14 k hk hkn
  · exact row15 k hk hkn
end A178916Finite

theorem OMA.solution : OMA.R_oeis_a178916_R1.H1 := A178916Finite.finite_bound
