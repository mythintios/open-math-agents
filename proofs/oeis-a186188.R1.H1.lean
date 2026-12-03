import OMAReductions.R_oeis_a186188_R1

open OMA.S_oeis_a186188

private theorem kolList_state (n : ℕ) :
    (kolStep^[n]) ([1, 2, 2], 2) = (kolList n, n + 2) := by
  have h : ((kolStep^[n]) ([1, 2, 2], 2)).2 = n + 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      change ((kolStep^[n]) ([1, 2, 2], 2)).2 + 1 = n + 1 + 2
      omega
  exact Prod.ext rfl h

private theorem kolList_succ (n : ℕ) :
    kolList (n + 1) = kolList n ++
      List.replicate ((kolList n).getD (n + 2) 1) (if n % 2 = 0 then 1 else 2) := by
  unfold kolList at *
  rw [Function.iterate_succ_apply', kolList_state]
  simp [kolStep]

private theorem kolList_mono {n m : ℕ} (h : n ≤ m) : kolList n <+: kolList m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih =>
    exact ih.trans (by rw [kolList_succ]; exact List.prefix_append _ _)

private theorem prefix_positive (n : ℕ) {a : ℕ} (h : a ∈ kolList n) : 0 < a := by
  induction n with
  | zero =>
    simp [kolList] at h
    omega
  | succ n ih =>
    rw [kolList_succ] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · have ha := List.eq_of_mem_replicate h
      split at ha <;> omega

private theorem prefix_length (n : ℕ) : n + 2 < (kolList n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := prefix_positive n (List.getElem_mem ih)
    rw [kolList_succ, List.length_append, List.length_replicate,
      List.getD_eq_getElem (kolList n) 1 ih]
    omega

private theorem headD_drop_eq_getD (w : List ℕ) (i : ℕ) :
    (w.drop i).headD 1 = w.getD i 1 := by
  simp [List.getD_eq_getElem?_getD]

-- A two-list queue stores the unread run lengths. The full output is stored in
-- reverse order, so appending a new run does not copy the existing prefix.
private structure RunState where
  outputRev : List ℕ
  ready : List ℕ
  pendingRev : List ℕ

private def RunState.unread (s : RunState) : List ℕ := s.ready ++ s.pendingRev.reverse

private def RunState.normalize (s : RunState) : List ℕ × List ℕ :=
  if s.ready.isEmpty then (s.pendingRev.reverse, []) else (s.ready, s.pendingRev)

private theorem normalize_unread (s : RunState) :
    s.normalize.1 ++ s.normalize.2.reverse = s.unread := by
  cases h : s.ready <;> simp [RunState.normalize, RunState.unread, h]

private theorem normalize_nonempty (s : RunState) (h : s.unread ≠ []) :
    s.normalize.1 ≠ [] := by
  cases hr : s.ready with
  | nil => simpa [RunState.normalize, RunState.unread, hr] using h
  | cons a r => simp [RunState.normalize, hr]

private def RunState.step (s : RunState) (i : ℕ) : RunState :=
  let (front, back) := s.normalize
  let runRev := (List.replicate (front.headD 1) (if i % 2 = 0 then 1 else 2)).reverse
  ⟨runRev ++ s.outputRev, front.tail, runRev ++ back⟩

private theorem step_spec (s : RunState) (i : ℕ) (h : s.unread ≠ []) :
    let run := List.replicate (s.unread.headD 1) (if i % 2 = 0 then 1 else 2)
    (s.step i).outputRev.reverse = s.outputRev.reverse ++ run ∧
      (s.step i).unread = s.unread.tail ++ run := by
  have he := normalize_unread s
  have hf := normalize_nonempty s h
  rcases hs : s.normalize with ⟨front, back⟩
  rw [hs] at he hf
  cases front with
  | nil => exact False.elim (hf rfl)
  | cons a r =>
    dsimp at he
    rw [← he]
    simp [RunState.step, hs, RunState.unread, List.reverse_append, List.append_assoc]

private def runState : ℕ → RunState
  | 0 => ⟨[2, 2, 1], [2], []⟩
  | i + 1 => (runState i).step i

private theorem runState_spec (n : ℕ) :
    (runState n).outputRev.reverse = kolList n ∧
      (runState n).unread = (kolList n).drop (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlen := prefix_length n
    have hne : (runState n).unread ≠ [] := by
      rw [ih.2, ne_eq, List.drop_eq_nil_iff]
      exact not_le_of_gt hlen
    have hs := step_spec (runState n) n hne
    dsimp only at hs
    rw [ih.1, ih.2, headD_drop_eq_getD, List.tail_drop] at hs
    constructor
    · simpa only [runState, kolList_succ] using hs.1
    · rw [runState, hs.2, kolList_succ, List.drop_append_of_le_length (by omega)]

private theorem countOnes_eq (n : ℕ) :
    A156077 n = ((kolList n).take n).count 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hlen : n < (kolList (n + 1)).length :=
      Nat.lt_trans (by omega) (prefix_length (n + 1))
    have hI : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext j
      simp
      omega
    have hnot : n + 1 ∉ (Finset.Icc 1 n).filter (fun k => kol k = 1) := by simp
    have htake : (kolList (n + 1)).take n = (kolList n).take n := by
      have h := (kolList_mono (Nat.le_succ n)).take n
      have hs : ((kolList n).take n).length = n := by
        have hlen := prefix_length n
        rw [List.length_take, min_eq_left (by omega)]
      rw [List.prefix_iff_eq_take, hs, List.take_take, min_self] at h
      exact h.symm
    have hk : kol (n + 1) = (kolList (n + 1))[n] := by
      unfold kol
      rw [Nat.add_sub_cancel, List.getD_eq_getElem (kolList (n + 1)) 0 hlen]
    rw [List.take_succ_eq_append_getElem hlen, List.count_append, htake, ← ih]
    nth_rw 1 [A156077]
    rw [hI, Finset.filter_insert]
    by_cases h : kol (n + 1) = 1
    · have h' : (kolList (n + 1))[n] = 1 := hk.symm.trans h
      simp [h, h', Finset.card_insert_of_notMem hnot, A156077]
    · have h' : (kolList (n + 1))[n] ≠ 1 := (hk ▸ h)
      simp [h, h', A156077]

private theorem countOnes_mono : Monotone A156077 := by
  intro n m hnm
  rw [countOnes_eq n, countOnes_eq m]
  exact (((kolList_mono hnm).take n).trans (List.take_prefix_take_left hnm)).count_le 1

private theorem countOnes_le_id : A156077 ≤ id := by
  intro n
  rw [countOnes_eq]
  exact List.count_le_length.trans (List.length_take_le n (kolList n))

private def fastCount (n : ℕ) : ℕ :=
  ((runState n).outputRev.reverse.take n).count 1

private theorem fastCount_eq : fastCount = A156077 := by
  funext n
  rw [countOnes_eq]
  exact congrArg (fun w : List ℕ => (w.take n).count 1) (runState_spec n).1

-- The first interval has only an upper test, and the last stops at 3000.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fast_endpoints : ∀ m : Fin 12,
    (0 < m.val → 1 < (fastCount^[m.val - 1]) (2 ^ m.val)) ∧
      (fastCount^[m.val + 1]) (min 3000 (2 ^ (m.val + 1) - 1)) = 1 := by
  decide +kernel

private theorem endpoints : ∀ m : Fin 12,
    (0 < m.val → 1 < (A156077^[m.val - 1]) (2 ^ m.val)) ∧
      (A156077^[m.val + 1]) (min 3000 (2 ^ (m.val + 1) - 1)) = 1 := by
  simpa only [fastCount_eq] using fast_endpoints

private theorem fixedOne (k : ℕ) : (A156077^[k]) 1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    decide

theorem OMA.solution : OMA.R_oeis_a186188_R1.H1 := by
  intro n hn hcap
  have hn0 : n ≠ 0 := by omega
  let m := Nat.log 2 n
  have hm : m < 12 := Nat.log_lt_of_lt_pow hn0 (by omega)
  have hleft : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
  have hr : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hright : n ≤ min 3000 (2 ^ (m + 1) - 1) := le_min hcap (by omega)
  obtain ⟨hl, hu⟩ := endpoints ⟨m, hm⟩
  have hupper : (A156077^[m + 1]) n = 1 := by
    apply le_antisymm
    · exact ((countOnes_mono.iterate (m + 1)) hright).trans_eq hu
    · exact (fixedOne (m + 1)).symm.le.trans ((countOnes_mono.iterate (m + 1)) hn)
  have ex : ∃ k : ℕ, 0 < k ∧ (A156077^[k]) n = 1 :=
    ⟨m + 1, by omega, hupper⟩
  let k := Nat.find ex
  have hk : 0 < k ∧ (A156077^[k]) n = 1 := Nat.find_spec ex
  have hk_upper : k ≤ m + 1 := Nat.find_min' ex ⟨by omega, hupper⟩
  have hk_lower : m ≤ k := by
    by_contra! h
    have hpos : 0 < m := by omega
    have hlo : 1 < (A156077^[m - 1]) n :=
      (hl hpos).trans_le ((countOnes_mono.iterate (m - 1)) hleft)
    have htime : (A156077^[m - 1]) n ≤ (A156077^[k]) n :=
      Function.antitone_iterate_of_le_id countOnes_le_id (show k ≤ m - 1 by omega) n
    exact (not_le_of_gt hlo) (htime.trans_eq hk.2)
  have hleast : IsLeast {j : ℕ | 0 < j ∧ (A156077^[j]) n = 1} k :=
    ⟨hk, fun _ hj => Nat.find_min' ex hj⟩
  have ha : A186188 n = k := hleast.csInf_eq
  rw [ha]
  change k = m ∨ k = m + 1
  omega
