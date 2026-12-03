import OMAStatements.S_oeis_a345877

namespace OMA.R_oeis_a345877_R1

open OMA.S_oeis_a345877

theorem upper (i n : ℕ) : a i n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a]
    | 1 => simp [a]
    | n + 2 =>
      rw [a]
      split
      · exact le_trans (Nat.div_le_self ..) (by have := ih (n+1) (by omega); omega)
      · omega

theorem step (i n : ℕ) (hn : 0 < n) :
    a i (n+1) = if i+1 ∣ a i n then a i n / (i+1) else n+1-a i n := by
  cases n with
  | zero => omega
  | succ n => rfl

theorem divide (i n z : ℕ) (hn : 0 < n) (hx : a i n = z*(i+1)) :
    a i (n+1) = z := by
  rw [step i n hn, hx, if_pos (dvd_mul_left ..), Nat.mul_div_cancel _ (by omega)]

theorem pair_exact (i n z : ℕ) (hn : 0 < n)
    (hx : a i n = z*(i+1)*(i+1)) : a i (n+2) = z :=
  divide i (n+1) z (by omega) (divide i n _ hn hx)

theorem pair_minus (i n z : ℕ) (hi : 0 < i) (hn : 0 < n)
    (hx : a i n + 1 = z*(i+1)*(i+1)) (hphase : ¬ i+1 ∣ n+2) :
    a i (n+4) = z := by
  have hb := upper i n
  have hd : i+1 ∣ a i n + 1 := hx ▸ dvd_mul_left _ _
  have hnd : ¬ i+1 ∣ a i n := by
    intro h
    have hone : i+1 ∣ 1 := by simpa using Nat.dvd_sub hd h
    exact (by have := Nat.le_of_dvd (by decide : 0 < 1) hone; omega)
  have he : a i (n+1) = n+1-a i n := by rw [step i n hn, if_neg hnd]
  have hnd' : ¬ i+1 ∣ a i (n+1) := by
    intro h
    apply hphase
    have hs := dvd_add h hd
    rwa [he, show n+1-a i n+(a i n+1) = n+2 by omega] at hs
  have he' : a i (n+2) = z*(i+1)*(i+1) := by
    rw [step i (n+1) (by omega), if_neg hnd', he]
    omega
  exact pair_exact i (n+2) z (by omega) he'

theorem seed_pos {r : ℕ} (hr : 0 < r) (w : List Bool) : 0 < (w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r) := by
  induction w with
  | nil => exact hr
  | cons b w ih => cases b <;> simp [List.foldr] <;> omega

theorem binary_block {r : ℕ} (hr : 0 < r) (w : List Bool) (n : ℕ)
    (ho : n % 2 = 1) (hx : a 1 n = (w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r)) :
    ∃ t, n ≤ t ∧ t % 2 = 1 ∧ a 1 t = r := by
  induction w generalizing n with
  | nil => exact ⟨n, le_rfl, ho, hx⟩
  | cons b w ih =>
    have hp := seed_pos hr w
    cases b with
    | false =>
      simp [List.foldr] at hx
      have hh := pair_exact 1 n ((w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r)) (by omega) (by omega)
      obtain ⟨t, ht, ht', hval⟩ := ih (n+2) (by omega) hh
      exact ⟨t, by omega, ht', hval⟩
    | true =>
      simp [List.foldr] at hx
      have hh := pair_minus 1 n ((w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r)) (by decide) (by omega) (by omega) (by omega)
      obtain ⟨t, ht, ht', hval⟩ := ih (n+4) (by omega) hh
      exact ⟨t, by omega, ht', hval⟩

theorem divide_run (i n m k : ℕ) (hn : 0 < n)
    (hx : a i n = (i+1)^k*m) : a i (n+k) = m := by
  induction k generalizing n with
  | zero => simpa using hx
  | succ k ih =>
    have h := divide i n ((i+1)^k*m) hn (by rw [hx, pow_succ]; ac_rfl)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1) (by omega) h

def H1 : Prop := ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ (t r : ℕ) (w : List Bool),
  B < t ∧ t % 2 = 0 ∧ ¬ 2 ∣ a 1 t ∧ (r = m ∨ r = 2*m) ∧ t+1-a 1 t = (w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r)

def H2 : Prop := ∀ i : ℕ, 2 ≤ i → ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ t k,
  B < t ∧ ¬ i+1 ∣ a i t ∧ t+1-a i t = (i+1)^k*m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a345877.main := by
  intro h₁ h₂ i hi m hm
  apply Set.infinite_of_forall_exists_gt
  intro B
  by_cases h : i = 1
  · subst i
    obtain ⟨t,r,w,ht,he,ha,hr,hseed⟩ := h₁ m hm B
    have hval : a 1 (t+1) = (w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r) := by rw [step 1 t (by omega), if_neg ha, hseed]
    obtain ⟨u,hu,_,hur⟩ := binary_block (by rcases hr with h|h <;> omega) w (t+1) (by omega) hval
    rcases hr with h|h
    · exact ⟨u, ⟨by omega, hur.trans h⟩, by omega⟩
    · have hdiv := divide 1 u m (by omega) (by omega)
      exact ⟨u+1, ⟨by omega, hdiv⟩, by omega⟩
  · obtain ⟨t,k,ht,ha,hh⟩ := h₂ i (by omega) m hm B
    have hval : a i (t+1) = (i+1)^k*m := by rw [step i t (by omega), if_neg ha, hh]
    exact ⟨t+1+k, ⟨by omega, divide_run i (t+1) m k (by omega) hval⟩, by omega⟩

/-- Trace an occurrence backwards through its entire chain of divisions. -/
theorem origin (i : ℕ) (hi : 0 < i) (n : ℕ) (hm : 2 ≤ a i n) :
    ∃ t k, 0 < t ∧ ¬ i+1 ∣ a i t ∧ n = t+1+k ∧
      t+1-a i t = (i+1)^k * a i n ∧ k + a i n ≤ t+1-a i t := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [a] at hm
    | 1 => simp [a] at hm
    | u+2 =>
      by_cases hd : i+1 ∣ a i (u+1)
      · have hv : a i (u+2) = a i (u+1) / (i+1) := by
          rw [step i (u+1) (by omega), if_pos hd]
        have hprod : a i (u+2) * (i+1) = a i (u+1) := by
          rw [hv, Nat.div_mul_cancel hd]
        have inc : a i (u+2) < a i (u+1) := by
          rw [← hprod, Nat.mul_succ]
          have hpos : 0 < a i (u+2) * i := Nat.mul_pos (by omega) hi
          omega
        obtain ⟨t,k,ht,hnd,hn,hs,hb⟩ := ih (u+1) (by omega) (by omega)
        refine ⟨t,k+1,ht,hnd,by omega,?_,by omega⟩
        rw [hs, ← hprod, pow_succ]
        ac_rfl
      · have hv := step i (u+1) (by omega)
        rw [if_neg hd] at hv
        exact ⟨u+1,0,by omega,hd,by omega,by simpa using hv.symm,by simpa using hv.le⟩

theorem dyadic_seed (m k : ℕ) : ∃ (r : ℕ) (w : List Bool), (r = m ∨ r = 2*m) ∧ (w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r) = 2^k*m := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact ⟨m,[],Or.inl rfl,by simp [List.foldr]⟩
    | 1 => exact ⟨2*m,[],Or.inr rfl,by simp [List.foldr]⟩
    | k+2 =>
      obtain ⟨r,w,hr,hw⟩ := ih k (by omega)
      exact ⟨r,false::w,hr,by simp [List.foldr, hw, pow_succ]; ring⟩

theorem converse (h : type_of% @OMA.S_oeis_a345877.main) : H1 ∧ H2 := by
  have sources (i : ℕ) (hi : 0 < i) (m : ℕ) (hm : 0 < m) (B : ℕ) :
      ∃ t k, B < t ∧ ¬ i+1 ∣ a i t ∧ t+1-a i t = (i+1)^k * ((i+1)*m) := by
    have hh := h i hi ((i+1)*m) (Nat.mul_pos (Nat.succ_pos i) hm)
    obtain ⟨n,hn,hnB⟩ := hh.exists_gt (2*B+3)
    change 1 ≤ n ∧ a i n = (i+1)*m at hn
    have hb : 2 ≤ a i n := by
      rw [hn.2]
      calc
        2 ≤ i+1 := by omega
        _ = (i+1)*1 := by simp
        _ ≤ (i+1)*m := Nat.mul_le_mul_left _ hm
    obtain ⟨t,k,_,hd,ht,hs,hbound⟩ := origin i hi n hb
    exact ⟨t,k,by omega,hd,by simpa [hn.2] using hs⟩
  constructor
  · intro m hm B
    obtain ⟨t,k,ht,hd,hs⟩ := sources 1 (by decide) m hm B
    have hh : t+1-a 1 t = 2^(k+1)*m := by rw [hs,pow_succ]; ring
    obtain ⟨r,w,hr,hw⟩ := dyadic_seed m (k+1)
    have hdiv : 2 ∣ t+1-a 1 t := by rw [hh,pow_succ]; exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
    have hb := upper 1 t
    exact ⟨t,r,w,ht,by omega,hd,hr,hh.trans hw.symm⟩
  · intro i hi m hm B
    obtain ⟨t,k,ht,hd,hs⟩ := sources i (by omega) m hm B
    exact ⟨t,k+1,ht,hd,by rw [hs,pow_succ]; ring⟩

theorem characterization : (type_of% @OMA.S_oeis_a345877.main) ↔ H1 ∧ H2 :=
  ⟨converse, fun h => OMA.R_oeis_a345877_R1.main h.1 h.2⟩

/-- A common duration lets both predecessors be used again in the same time residue. -/
theorem synchronized_minus (i n z : ℕ) (hi : 0 < i) (hn : 0 < n)
    (hx : a i n + 1 = (i+1)^(2*i)*z) (hp : ¬ i+1 ∣ n+2) :
    a i (n+2*(i+1)) = z := by
  let k := 2*i-2
  have he : 2*i = k+2 := by dsimp [k]; omega
  have hv := pair_minus i n ((i+1)^k*z) hi hn (by rw [hx, he, pow_succ, pow_succ]; ac_rfl) hp
  have final := divide_run i (n+4) z k (by omega) hv
  convert final using 2
  dsimp [k]
  omega

theorem synchronized_word (i n r : ℕ) (hi : 0 < i) (hn : 0 < n) (hr : 0 < r)
    (w : List Bool) (hp : ¬ i+1 ∣ n+2)
    (hx : a i n = w.foldr (fun (b : Bool) (z : ℕ) =>
      if b then (i+1)^(2*i)*z-1 else (i+1)^(2*(i+1))*z) r) :
    a i (n+2*(i+1)*w.length) = r := by
  induction w generalizing n with
  | nil => simpa using hx
  | cons b w ih =>
    let z := w.foldr (fun (c : Bool) (v : ℕ) =>
      if c then (i+1)^(2*i)*v-1 else (i+1)^(2*(i+1))*v) r
    have hz : 0 < z := by
      dsimp [z]
      clear ih hx hp
      induction w with
      | nil => exact hr
      | cons c w h =>
        simp only [List.foldr_cons]
        split
        · have hb : 1 < (i+1)^(2*i) := Nat.one_lt_pow (by omega) (by omega)
          have hle := Nat.le_mul_of_pos_right ((i+1)^(2*i)) h
          omega
        · positivity
    have next : a i (n+2*(i+1)) = z := by
      cases b with
      | false => exact divide_run i n z _ hn hx
      | true =>
        apply synchronized_minus i n z hi hn _ hp
        change a i n = (i+1)^(2*i)*z-1 at hx
        have hprod : 0 < (i+1)^(2*i)*z := Nat.mul_pos (pow_pos (by omega) _) hz
        omega
    have hnext : ¬ i+1 ∣ n+2*(i+1)+2 := by
      rw [show n+2*(i+1)+2 = (n+2)+2*(i+1) by omega]
      intro hsum
      apply hp
      exact (Nat.dvd_add_iff_left (dvd_mul_left (i+1) 2)).mpr hsum
    have hrec := ih (n+2*(i+1)) (by omega) hnext next
    simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hrec

theorem balance_step (i n : ℕ) (hn : 0 < n) :
    min (a i n) (n+1-a i n) ≤ (i+1) * min (a i (n+1)) (n+2-a i (n+1)) := by
  have hb := upper i n
  by_cases hd : i+1 ∣ a i n
  · rw [step i n hn, if_pos hd]
    have he := Nat.div_mul_cancel hd
    have hle := Nat.div_le_self (a i n) (i+1)
    rw [mul_min]
    apply le_min
    · rw [Nat.mul_comm, he]; exact min_le_left .. 
    · calc
        _ ≤ n+1-a i n := min_le_right .. 
        _ ≤ n+2-a i n / (i+1) := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  · rw [step i n hn, if_neg hd]
    apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
    apply le_min
    · exact min_le_right ..
    · have h := min_le_left (a i n) (n+1-a i n)
      omega

theorem balance_run (i n j : ℕ) (hn : 0 < n) :
    min (a i n) (n+1-a i n) ≤ (i+1)^j * min (a i (n+j)) (n+j+1-a i (n+j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (balance_step i (n+j) (by omega)))

/-- After a return to one at a time divisible by the base, the next small hit takes time. -/
theorem return_gap (i t j : ℕ) (hi : 0 < i) (ht : 0 < t) (hd : i+1 ∣ t)
    (hx : a i t = 1) : t ≤ (i+1)^(j+1) * a i (t+2+j) := by
  have hone : ¬ i+1 ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 1) h; omega
  have hstart : a i (t+1) = t := by rw [step i t ht,hx,if_neg hone]; omega
  have hquot : a i (t+2) = t/(i+1) := by rw [step i (t+1) (by omega),hstart,if_pos hd]
  have hsmall : t/(i+1) ≤ t+2+1-t/(i+1) := by
    have he := Nat.div_mul_cancel hd
    have hle := Nat.mul_le_mul_left (t/(i+1)) (show 2 ≤ i+1 by omega)
    omega
  have bound := balance_run i (t+2) j (by omega)
  rw [hquot, min_eq_left hsmall] at bound
  have hh := Nat.mul_le_mul_left (i+1)
    (bound.trans (Nat.mul_le_mul_left _ (min_le_left ..)))
  rwa [← Nat.mul_assoc, ← pow_succ', Nat.mul_comm (i+1) (t/(i+1)), Nat.div_mul_cancel hd] at hh

theorem binary_failed_immediate_return : a 1 4 = 1 ∧ a 1 7 = 1 ∧ a 1 10 = 1 ∧ a 1 11 = 10 ∧ a 1 12 = 5 :=
  by decide

set_option maxRecDepth 8192 in
theorem mixed_return : a 1 60 = 1 ∧ a 1 63 = 15 ∧ a 1 67 = 4 ∧ a 1 69 = 1 :=
  by decide

set_option maxRecDepth 8192 in
theorem phase_counterexample : a 2 22 = 17 ∧ a 2 23 = 6 ∧ a 2 26 = 3 :=
  by decide

/-- Follow the low progression from one until a high-side division intervenes. -/
theorem one_ramp (i t j : ℕ) (ht : 0 < t) (hx : a i t = 1)
    (hj : j ≤ i) (havoid : ∀ u < j, ¬ i+1 ∣ t+u) :
    a i (t+2*j) = 1+j := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have prev := ih (by omega) (fun u hu => havoid u (by omega))
    have low : ¬ i+1 ∣ 1+j := by
      intro hd
      have := Nat.le_of_dvd (show 0 < 1+j by omega) hd
      omega
    have high : a i (t+2*j+1) = t+j := by
      rw [step i (t+2*j) (by omega), prev, if_neg low]
      omega
    rw [show t+2*(j+1) = (t+2*j+1)+1 by omega, step i _ (by omega), high,
      if_neg (havoid j (by omega))]
    omega

theorem next_multiple (i t : ℕ) :
    ∃ s ≤ i, i+1 ∣ t+s ∧ ∀ u < s, ¬ i+1 ∣ t+u := by
  have hex : ∃ s, s ≤ i ∧ i+1 ∣ t+s := by
    by_cases h : t % (i+1) = 0
    · exact ⟨0, by omega, by simpa using Nat.dvd_of_mod_eq_zero h⟩
    · have hlt := Nat.mod_lt t (Nat.succ_pos i)
      have hrepr := Nat.mod_add_div t (i+1)
      refine ⟨i+1-t%(i+1),by omega, t/(i+1)+1,?_⟩
      calc
        t+(i+1-t%(i+1)) =
            (t%(i+1)+(i+1)*(t/(i+1)))+(i+1-t%(i+1)) := congrArg (· + _) hrepr.symm
        _ = (i+1)*(t/(i+1)) + (t%(i+1)+(i+1-t%(i+1))) := by ac_rfl
        _ = (i+1)*(t/(i+1)+1) := by rw [Nat.add_sub_of_le hlt.le, Nat.mul_succ]
  obtain ⟨hle,hd⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hle,hd,?_⟩
  intro u hu h
  exact Nat.find_min hex hu ⟨by omega,h⟩

/-- Within a bounded number of steps of every visit to one, both a value and its
    reflected complement are large. This is unconditional in the base. -/
theorem excursion_from_one (i t : ℕ) (hi : 0 < i) (ht : 0 < t) (hx : a i t = 1) :
    ∃ u, t < u ∧ u ≤ t+2*i+3 ∧ t ≤ (i+1)*min (a i u) (u+1-a i u) := by
  obtain ⟨s,hs,hd,ha⟩ := next_multiple i t
  have low := one_ramp i t s ht hx hs ha
  have middle (v z : ℕ) (hz : z ≤ v) (hdz : i+1 ∣ z) (hh : a i v = z) (hv : 0 < v) :
      z ≤ (i+1)*min (a i (v+1)) (v+2-a i (v+1)) := by
    rw [step i v hv,hh,if_pos hdz]
    have he := Nat.div_mul_cancel hdz
    have hle := Nat.mul_le_mul_left (z/(i+1)) (show 2 ≤ i+1 by omega)
    rw [min_eq_left (show z/(i+1) ≤ v+2-z/(i+1) by omega), Nat.mul_comm, he]
  by_cases hsi : s < i
  · have hnd : ¬ i+1 ∣ 1+s := fun h => by
      have := Nat.le_of_dvd (show 0 < 1+s by omega) h
      omega
    have high : a i (t+2*s+1) = t+s := by
      rw [step i (t+2*s) (by omega), low, if_neg hnd]
      omega
    have hh := middle (t+2*s+1) (t+s) (by omega) hd high (by omega)
    exact ⟨t+2*s+2,by omega,by omega,le_trans (by omega : t ≤ t+s) hh⟩
  · have heq : s = i := by omega
    subst s
    let v := t+2*i+1
    have hv : a i v = 1 := divide i (t+2*i) 1 (by omega) (by omega)
    have hdv : i+1 ∣ v := by
      have hh := dvd_add hd (dvd_refl (i+1))
      simpa only [show t+i+(i+1) = v by dsimp [v]; omega] using hh
    have hone : ¬ i+1 ∣ 1 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 1) h; omega
    have hv' : a i (v+1) = v := by rw [step i v (by dsimp [v]; omega), hv, if_neg hone]; omega
    have hh := middle (v+1) v (by omega) hdv hv' (by omega)
    exact ⟨v+2,by dsimp [v]; omega,by dsimp [v]; omega,le_trans (by dsimp [v]; omega : t ≤ v) hh⟩

theorem quiet_window (i t L M : ℕ) (hi : 0 < i) (hx : a i t = 1)
    (ht : (i+1)^(L+1)*M < t) :
    ∃ u, t < u ∧ u ≤ t+2*i+3 ∧ ∀ j ≤ L, M < a i (u+j) := by
  obtain ⟨u,hu,hu',hbal⟩ := excursion_from_one i t hi (by omega) hx
  refine ⟨u,hu,hu',?_⟩
  intro j hj
  have hh := balance_run i u j (by omega)
  have bound := hbal.trans (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _
    (min_le_left (a i (u+j)) (u+j+1-a i (u+j))))))
  rw [← Nat.mul_assoc, ← pow_succ'] at bound
  by_contra! hsmall
  have hp : (i+1)^(j+1) ≤ (i+1)^(L+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul hp hsmall))) ht
theorem ramp (i t m j : ℕ) (ht : 0 < t) (hx : a i t = m)
    (hl : ∀ u < j, ¬ i+1 ∣ m+u) (hh : ∀ u < j, ¬ i+1 ∣ t+1-m+u) :
    a i (t+2*j) = m+j := by
  have hb := upper i t
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have prev := ih (fun u hu => hl u (by omega)) (fun u hu => hh u (by omega))
    have high : a i (t+2*j+1) = t+1-m+j := by
      rw [step i (t+2*j) (by omega), prev, if_neg (hl j (by omega))]
      omega
    rw [show t+2*(j+1) = (t+2*j+1)+1 by omega, step i _ (by omega), high,
      if_neg (hh j (by omega))]
    omega

/-- Starting from any fixed positive value, small terms must soon give way to a
    stretch in which both the value and the reflected complement are large. -/
theorem excursion (i m : ℕ) (hi : 0 < i) (hm : 0 < m) (t : ℕ) (hx : a i t = m) :
    ∃ u, t < u ∧ u ≤ t+(2*i+3)*m ∧ t+1-m ≤ (i+1)*min (a i u) (u+1-a i u) := by
  induction m using Nat.strong_induction_on generalizing t with
  | h m ih =>
    have hb := upper i t
    by_cases h1 : m = 1
    · rw [h1] at hx ⊢
      simpa [Nat.add_assoc] using excursion_from_one i t hi (by omega) hx
    obtain ⟨l,hl,hdl,hal⟩ := next_multiple i m
    obtain ⟨s,hs,hds,has⟩ := next_multiple i (t+1-m)
    by_cases hfirst : l ≤ s
    · have hp := ramp i t m l (by omega) hx hal (fun j hj => has j (by omega))
      let b := (m+l)/(i+1)
      have he : b*(i+1) = m+l := Nat.div_mul_cancel hdl
      have hpos : 0 < b := by
        apply Nat.pos_of_ne_zero
        intro hzero
        rw [hzero, Nat.zero_mul] at he
        omega
      have hlt : b < m := by
        by_contra! h
        have hmul := Nat.mul_le_mul_right (i+1) h
        rw [he,Nat.mul_succ] at hmul
        have hh := Nat.mul_le_mul_right i (show 2 ≤ m by omega)
        omega
      have hv := divide i (t+2*l) b (by omega) (hp.trans he.symm)
      obtain ⟨u,hu,hlen,hbal⟩ := ih b hlt hpos (t+2*l+1) hv
      have hmul := Nat.mul_le_mul_left (2*i+3) (show b+1 ≤ m by omega)
      rw [Nat.mul_succ] at hmul
      exact ⟨u,by omega,by omega,le_trans (by omega : t+1-m ≤ t+2*l+1+1-b) hbal⟩
    · have hp := ramp i t m s (by omega) hx (fun j hj => hal j (by omega)) has
      let v := t+2*s+1
      let z := t+1-m+s
      have high : a i v = z := by
        dsimp [v,z]
        rw [step i (t+2*s) (by omega), hp, if_neg (hal s (by omega))]
        omega
      have hq : a i (v+1) = z/(i+1) := by
        rw [step i v (by dsimp [v]; omega), high, if_pos hds]
      have he : z/(i+1)*(i+1) = z := Nat.div_mul_cancel hds
      have hle := Nat.mul_le_mul_left (z/(i+1)) (show 2 ≤ i+1 by omega)
      have hzv : z ≤ v := by dsimp [v,z]; omega
      have hmin : z/(i+1) ≤ v+1+1-z/(i+1) := by omega
      have hmul := Nat.le_mul_of_pos_right (2*i+3) hm
      refine ⟨v+1,by dsimp [v]; omega,by dsimp [v]; omega,?_⟩
      rw [hq, min_eq_left hmin,Nat.mul_comm,he]
      dsimp [z]
      omega

theorem quiet_window_from_hit (i m t L M : ℕ) (hi : 0 < i) (hm : 0 < m) (hx : a i t = m)
    (ht : (i+1)^(L+1)*M < t+1-m) :
    ∃ u, t < u ∧ u ≤ t+(2*i+3)*m ∧ ∀ j ≤ L, M < a i (u+j) := by
  obtain ⟨u,hu,hu',hbal⟩ := excursion i m hi hm t hx
  refine ⟨u,hu,hu',?_⟩
  intro j hj
  have hh := balance_run i u j (by omega)
  have bound := hbal.trans (Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _
    (min_le_left (a i (u+j)) (u+j+1-a i (u+j))))))
  rw [← Nat.mul_assoc, ← pow_succ'] at bound
  by_contra! hsmall
  have hp : (i+1)^(j+1) ≤ (i+1)^(L+1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (not_lt_of_ge (bound.trans (Nat.mul_le_mul hp hsmall))) ht
/-- For every prescribed window width, each sufficiently late window contains at
    most the same constant number of occurrences, independent of the width. -/
theorem late_hit_count (i m N L : ℕ) (hi : 0 < i) (hm : 0 < m)
    (hN : (i+1)^(L+1)*m < N+1-m) :
    ((Finset.Icc N (N+L)).filter (fun t => a i t = m)).card ≤ (2*i+3)*m := by
  let S := (Finset.Icc N (N+L)).filter (fun t => a i t = m)
  change S.card ≤ _
  by_cases hs : S.Nonempty
  · let t := S.min' hs
    have htm : t ∈ S := Finset.min'_mem S hs
    obtain ⟨hb,hx⟩ := Finset.mem_filter.mp htm
    obtain ⟨ht,_⟩ := Finset.mem_Icc.mp hb
    obtain ⟨u,hu,hlen,hquiet⟩ := quiet_window_from_hit i m t L m hi hm hx (by omega)
    have hsub : S ⊆ Finset.Ico t u := by
      intro v hv
      have htv : t ≤ v := Finset.min'_le S v hv
      obtain ⟨hr,hv'⟩ := Finset.mem_filter.mp hv
      have hvmax := (Finset.mem_Icc.mp hr).2
      apply Finset.mem_Ico.mpr
      refine ⟨htv,?_⟩
      by_contra! h
      have hh := hquiet (v-u) (by omega)
      rw [show u+(v-u)=v by omega,hv'] at hh
      omega
    have hh := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- At the even-time hit t = 10 the reflected value is outside both binary
    predecessor families for 1, for every possible finite word. -/
theorem ten_outside (r : ℕ) (hr : r = 1 ∨ r = 2) (w : List Bool) :
    w.foldr (fun (b : Bool) (z : ℕ) => 4*z - b.toNat) r ≠ 10 := by
  cases w with
  | nil => simpa using (show r ≠ 10 by omega)
  | cons b w =>
    cases b with
    | false => change 4 * _ - 0 ≠ 10; omega
    | true => change 4 * _ - 1 ≠ 10; omega
theorem positive (i n : ℕ) (hn : 0 < n) : 0 < a i n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => simp [a]
    | n+2 =>
      have hp := ih (n+1) (by omega) (by omega)
      have hb := upper i (n+1)
      rw [a]
      split
      next h => exact Nat.div_pos (Nat.le_of_dvd hp h) (by omega)
      next => omega

theorem strict_upper (i n : ℕ) (hn : 2 ≤ n) : a i n < n := by
  obtain ⟨u, rfl⟩ : ∃ u, n=u+2 := ⟨n-2, by omega⟩
  have hp := positive i (u+1) (by omega)
  have hb := upper i (u+1)
  rw [a]
  split
  · have := Nat.div_le_self (a i (u+1)) (i+1); omega
  · omega

/-- This equivalence uses only recurrence of one for the forward implication. -/
theorem one_iff_power_reflections (i : ℕ) (hi : 0 < i) :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ a i n = 1} ↔
      ∀ B : ℕ, ∃ t k, B < t ∧ ¬ i+1 ∣ a i t ∧ t+1-a i t = (i+1)^(k+1) := by
  constructor
  · intro h B
    obtain ⟨n,hn,hnB⟩ := h.exists_gt (2*B+5)
    change 1 ≤ n ∧ a i n = 1 at hn
    obtain ⟨u,rfl⟩ : ∃ u, n = u+1 := ⟨n-1,by omega⟩
    have hu := strict_upper i u (by omega)
    have hstep := step i u (by omega)
    have hv : a i u = i+1 := by
      split at hstep
      next hd =>
        have hh := Nat.div_mul_cancel hd
        rw [← hstep, hn.2, Nat.one_mul] at hh
        exact hh.symm
      next => omega
    obtain ⟨t,k,_,ht,htime,hreflect,hlen⟩ := origin i hi u (by omega)
    exact ⟨t,k,by omega,ht,by simpa [hv,pow_succ] using hreflect⟩
  · intro h
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨t,k,ht,hd,hs⟩ := h B
    have hv : a i (t+1) = (i+1)^(k+1)*1 := by
      rw [step i t (by omega), if_neg hd, hs, Nat.mul_one]
    exact ⟨t+1+(k+1),⟨by omega, divide_run i (t+1) 1 (k+1) (by omega) hv⟩,by omega⟩
/-- For a fixed base it suffices to attain each positive value once. Taking a
    single hit of an arbitrarily high multiple forces a later hit of its quotient. -/
theorem recurrence_iff_coverage (i : ℕ) (hi : 0 < i) :
    (∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a i n = m}) ↔
      ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a i n = m := by
  constructor
  · intro h m hm
    exact (h m hm).nonempty
  · intro h m hm
    apply Set.infinite_of_forall_exists_gt
    intro B
    have hpos : 0 < (i+1)^(B+1)*m := Nat.mul_pos (pow_pos (Nat.succ_pos i) _) hm
    obtain ⟨n,hn,hv⟩ := h _ hpos
    exact ⟨n+(B+1),⟨by omega,divide_run i n m (B+1) hn hv⟩,by omega⟩

theorem exact_iff_coverage : (type_of% @OMA.S_oeis_a345877.main) ↔
    ∀ i : ℕ, 1 ≤ i → ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a i n = m := by
  constructor
  · intro h i hi
    exact (recurrence_iff_coverage i hi).mp (h i hi)
  · intro h i hi
    exact (recurrence_iff_coverage i hi).mpr (h i hi)
end OMA.R_oeis_a345877_R1
