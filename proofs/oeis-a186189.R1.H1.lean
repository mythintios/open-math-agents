import OMAReductions.R_oeis_a186189_R1

open OMA.S_oeis_a186189

private theorem kolakoskiPrefix_mono {n m : ℕ} (h : n ≤ m) :
    kolakoskiPrefix n <+: kolakoskiPrefix m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ m hm ih =>
    exact ih.trans (by rw [kolakoskiPrefix]; exact List.prefix_append _ _)

private theorem countTwos_mono : Monotone countTwos := by
  intro n m hnm
  unfold countTwos
  exact (((kolakoskiPrefix_mono hnm).take n).trans (List.take_prefix_take_left hnm)).count_le 2

private theorem countTwos_le_id : countTwos ≤ id := by
  intro n
  exact List.count_le_length.trans (List.length_take_le n (kolakoskiPrefix n))

private theorem prefix_positive (n : ℕ) {a : ℕ} (h : a ∈ kolakoskiPrefix n) : 0 < a := by
  induction n with
  | zero =>
    simp [kolakoskiPrefix] at h
    omega
  | succ n ih =>
    rw [kolakoskiPrefix] at h
    rcases List.mem_append.mp h with h | h
    · exact ih h
    · have ha := List.eq_of_mem_replicate h
      split at ha <;> omega

private theorem prefix_length (n : ℕ) : n + 2 < (kolakoskiPrefix n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := prefix_positive n (List.getElem_mem ih)
    rw [kolakoskiPrefix, List.length_append, List.length_replicate,
      List.getD_eq_getElem (kolakoskiPrefix n) 1 ih]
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
    (runState n).outputRev.reverse = kolakoskiPrefix n ∧
      (runState n).unread = (kolakoskiPrefix n).drop (n + 2) := by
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
    · simpa only [runState, kolakoskiPrefix] using hs.1
    · rw [runState, hs.2, kolakoskiPrefix, List.drop_append_of_le_length (by omega)]

private def fastCount (n : ℕ) : ℕ :=
  ((runState n).outputRev.reverse.take n).count 2

private theorem fastCount_eq : fastCount = countTwos := by
  funext n
  exact congrArg (fun w : List ℕ => (w.take n).count 2) (runState_spec n).1

-- The first interval has only an upper test, and the last stops at 3000.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fast_endpoints : ∀ m : Fin 12,
    (0 < m.val → 1 < (fastCount^[m.val - 1]) (2 ^ m.val)) ∧
      (fastCount^[m.val + 1]) (min 3000 (2 ^ (m.val + 1) - 1)) ≤ 1 := by
  decide +kernel

private theorem endpoints : ∀ m : Fin 12,
    (0 < m.val → 1 < (countTwos^[m.val - 1]) (2 ^ m.val)) ∧
      (countTwos^[m.val + 1]) (min 3000 (2 ^ (m.val + 1) - 1)) ≤ 1 := by
  simpa only [fastCount_eq] using fast_endpoints

theorem OMA.solution : OMA.R_oeis_a186189_R1.H1 := by
  intro n hn hcap
  let m := Nat.log 2 n
  have hm : m < 12 := Nat.log_lt_of_lt_pow hn.ne' (by omega)
  have hleft : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hr : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hright : n ≤ min 3000 (2 ^ (m + 1) - 1) := le_min hcap (by omega)
  obtain ⟨hl, hu⟩ := endpoints ⟨m, hm⟩
  have hupper : (countTwos^[m + 1]) n ≤ 1 :=
    ((countTwos_mono.iterate (m + 1)) hright).trans hu
  have ex : ∃ k : ℕ, 0 < k ∧ (countTwos^[k]) n ≤ 1 :=
    ⟨m + 1, by omega, hupper⟩
  let k := Nat.find ex
  have hk : 0 < k ∧ (countTwos^[k]) n ≤ 1 := Nat.find_spec ex
  have hk_upper : k ≤ m + 1 := Nat.find_min' ex ⟨by omega, hupper⟩
  have hk_lower : m ≤ k := by
    by_contra! h
    have hpos : 0 < m := by omega
    have hlo : 1 < (countTwos^[m - 1]) n :=
      (hl hpos).trans_le ((countTwos_mono.iterate (m - 1)) hleft)
    have htime : (countTwos^[m - 1]) n ≤ (countTwos^[k]) n :=
      Function.antitone_iterate_of_le_id countTwos_le_id (show k ≤ m - 1 by omega) n
    exact (not_le_of_gt hlo) (htime.trans hk.2)
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · intro j hj
    exact Nat.find_min' ex hj
  · change k = m ∨ k = m + 1
    omega
