import OMAReductions.R_oeis_a210722_R1

namespace DivisorSums

open Finset

def Full (S : Finset ℕ) : Prop :=
  ∀ j ≤ S.sum id, ∃ t : Finset ℕ, t ⊆ S ∧ t.sum id = j

theorem full_empty : Full ∅ := by
  intro j hj
  simp at hj
  exact ⟨∅,by simp,by simp [hj]⟩

theorem full_insert {S : Finset ℕ} {a : ℕ} (h : Full S) (ha : a ≤ S.sum id + 1) :
    Full (insert a S) := by
  by_cases hm : a ∈ S
  · rwa [insert_eq_of_mem hm]
  intro j hj
  rw [sum_insert hm] at hj
  change j ≤ a + S.sum id at hj
  by_cases hsmall : j ≤ S.sum id
  · obtain ⟨t,ht,he⟩ := h j hsmall
    exact ⟨t,ht.trans (subset_insert _ _),he⟩
  · obtain ⟨t,ht,he⟩ := h (j-a) (by omega)
    have hnt : a ∉ t := fun hx => hm (ht hx)
    refine ⟨insert a t,insert_subset_insert _ ht,?_⟩
    rw [sum_insert hnt,he]
    change a + (j-a) = j
    omega

theorem full_union {S : Finset ℕ} (h : Full S) (D : Finset ℕ)
    (hbound : ∀ a ∈ D, a ≤ S.sum id + 1) : Full (S ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simpa
  | @insert a T ha ih =>
    rw [union_insert]
    apply full_insert (ih (fun d hd => hbound d (mem_insert_of_mem hd)))
    have hle : S.sum id ≤ (S ∪ T).sum id := Finset.sum_le_sum_of_subset_of_nonneg
      Finset.subset_union_left (fun _ _ _ => Nat.zero_le _)
    exact (hbound a (mem_insert_self _ _)).trans (by omega)

def Certificate (m : ℕ) : Prop :=
  0 < m ∧ Full m.divisors

def check (m : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, total, [] => decide (m ≤ total+1)
  | prev, total, d::ds =>
    decide (prev < d ∧ d ∣ m ∧ d ≤ total+1) && check m d (d+total) ds

theorem check_sound {m : ℕ} (hm : 0 < m) (ds : List ℕ) (S : Finset ℕ) (prev total : ℕ)
    (ok : check m prev total ds = true) (hS : Full S) (hsub : S ⊆ m.divisors)
    (hsum : S.sum id = total) (hub : ∀ x ∈ S, x ≤ prev) : Full m.divisors := by
  induction ds generalizing S prev total with
  | nil =>
    have hv : m ≤ total+1 := by simpa [check] using ok
    have hu := full_union hS m.divisors (fun d hd =>
      (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1).trans (show m ≤ S.sum id+1 by omega))
    rwa [Finset.union_eq_right.mpr hsub] at hu
  | cons d ds ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨hlt,hd,hgap⟩,ht⟩ := ok
    have hnot : d ∉ S := fun hmem => (not_lt_of_ge (hub d hmem)) hlt
    apply ih (insert d S) d (d+total) ht (full_insert hS (by omega))
    · exact insert_subset (Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩) hsub
    · exact (sum_insert hnot).trans (congrArg (fun u : ℕ => d + u) hsum)
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact (hub _ hx).trans hlt.le

theorem certify {m : ℕ} (ds : List ℕ) (hm : 0 < m) (ok : check m 0 0 ds = true) :
    Certificate m :=
  ⟨hm,check_sound hm ds ∅ 0 0 ok full_empty (by simp) (by simp) (by simp)⟩



def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131]

def testPrime (x : ℕ) : Bool :=
  if x < 17689 then decide (2 ≤ x) &&
    trialDivisors.all (fun d => x == d || x % d != 0)
  else decide x.Prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem divisor_table : ∀ p : Fin 134, p.val.Prime → p.val ∈ trialDivisors := by decide

theorem testPrime_correct (x : ℕ) : testPrime x = true ↔ x.Prime := by
  by_cases hx : x < 17689
  · simp only [testPrime, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hl,ht⟩
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
      have hb : x.minFac < 134 := by
        by_contra! h
        nlinarith
      have hmf := Nat.minFac_prime (by omega : x ≠ 1)
      rcases ht x.minFac (divisor_table ⟨x.minFac,hb⟩ hmf) with h | h
      · exact hp (h.symm ▸ hmf)
      · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd x))
    · intro hp
      refine ⟨hp.two_le, fun d hd => ?_⟩
      by_cases h : x % d = 0
      · have hall : ∀ z ∈ trialDivisors, z ≠ 1 := by decide
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with e | e
        · exact False.elim (hall d hd e)
        · exact Or.inl e.symm
      · exact Or.inr h
  · simp [testPrime,hx]


open OMA.S_oeis_a210722

def practicalCheck (m : ℕ) (ds : List ℕ) : Bool := decide (0 < m) && check m 0 0 ds

theorem practical_of_check {m : ℕ} {ds : List ℕ} (h : practicalCheck m ds = true) : Practical m := by
  simp only [practicalCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  exact certify ds h.1 h.2



def exceptions : Finset ℕ := {1,2,3,4,5,6,7,8,10,520,689,740}

theorem bounds {n p q k : ℕ} (h : P n p q k) :
    p ≤ n ∧ q ≤ n ∧ k ≤ n ∧ 2^k ≤ n := by
  have he := h.1
  have hk := Nat.lt_two_pow_self (n := k)
  have hc : 2 - n%2 = 1 ∨ 2 - n%2 = 2 := by omega
  rcases hc with hc | hc <;> rw [hc] at he <;> omega

theorem finite_tuples (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite :=
  ((Set.finite_le_nat n).prod ((Set.finite_le_nat n).prod (Set.finite_le_nat n))).subset (by
    rintro ⟨p,q,k⟩ h
    obtain ⟨hp,hq,hk,_⟩ := bounds h
    exact ⟨hp,hq,hk⟩)

def partialSum (m t : ℕ) : ℕ :=
  ((Finset.range (t+1)).filter (fun d => d ∣ m)).sum id

theorem practical_bound {m : ℕ} (h : Practical m) {t : ℕ} (ht : t ≤ m) :
    t ≤ partialSum m t := by
  have hm : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,h.1.ne'⟩
  have htotal : m ≤ m.divisors.sum id :=
    Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hm
  obtain ⟨s,hsub,heq⟩ := h.2 t (ht.trans htotal)
  have hs : s ⊆ (Finset.range (t+1)).filter (fun d => d ∣ m) := by
    intro d hd
    have hdt : d ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by change s.sum id = t at heq; omega),
      (Nat.mem_divisors.mp (hsub hd)).1⟩
  change s.sum id = t at heq
  calc
    t = s.sum id := heq.symm
    _ ≤ partialSum m t := Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

def feasible (m : ℕ) : Bool :=
  [2,4,8,13,16].all fun t => decide (t ≤ m → t ≤ partialSum m t)

theorem feasible_true {m : ℕ} (h : Practical m) : feasible m = true := by
  apply List.all_eq_true.mpr
  intro t _
  exact decide_eq_true (practical_bound h)

def candidate (n p k : ℕ) : Bool :=
  let q := n - ((2-n%2)*p + 2^k)
  testPrime p && testPrime (q-1) && testPrime (q+1) &&
    (feasible (p-1) && feasible (p+1) && feasible q)

theorem candidate_true {n p q k : ℕ} (h : P n p q k) : candidate n p k = true := by
  obtain ⟨he,hp,hm,hq,hl,hr,hs⟩ := h
  have eq : n - ((2-n%2)*p + 2^k) = q := by omega
  simp only [candidate,eq,Bool.and_eq_true,testPrime_correct]
  exact ⟨⟨⟨hp,hm⟩,hq⟩,⟨feasible_true hl,feasible_true hr⟩,feasible_true hs⟩

def noCandidate (n : ℕ) : Bool :=
  (List.range (n+1)).all fun p => (List.range 10).all fun k => !(candidate n p k)

theorem excluded {n : ℕ} (hex : n ∈ exceptions) {p q k : ℕ} (h : P n p q k)
    (hv : noCandidate n = true) : False := by
  have hsmall : n ≤ 740 := by
    simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at hex
    omega
  obtain ⟨hle,_,_,hpw⟩ := bounds h
  have hk : k < 10 := by
    by_contra! hge
    have he : (2:ℕ)^10 ≤ 2^k := Nat.pow_le_pow_right (by decide) hge
    omega
  have hrow := List.all_eq_true.mp hv p (List.mem_range.mpr (by omega))
  have hno := List.all_eq_true.mp hrow k (List.mem_range.mpr hk)
  simpa [candidate_true h] using hno


structure Row where
  p : ℕ
  q : ℕ
  k : ℕ
  leftCert : List ℕ
  rightCert : List ℕ
  qCert : List ℕ

def validRow (n : ℕ) (r : Row) : Bool :=
  if n ∈ exceptions then true else
    decide ((2-n%2)*r.p + r.q + 2^r.k = n) &&
      (testPrime r.p && testPrime (r.q-1) && testPrime (r.q+1)) &&
      (practicalCheck (r.p-1) r.leftCert && practicalCheck (r.p+1) r.rightCert &&
        practicalCheck r.q r.qCert)

def Good (n : ℕ) : Prop := n ∉ exceptions → 0 < a n

theorem good_of_row (n : ℕ) (r : Row) (h : validRow n r = true) : Good n := by
  intro hn
  rw [validRow,if_neg hn] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq,testPrime_correct] at h
  obtain ⟨⟨he,⟨hp,hm⟩,hp'⟩,⟨hl,hr⟩,hq⟩ := h
  have hw : P n r.p r.q r.k :=
    ⟨he,hp,hm,hp',practical_of_check hl,practical_of_check hr,practical_of_check hq⟩
  exact (Set.ncard_pos (finite_tuples n)).mpr ⟨(r.p,r.q,r.k),hw⟩


def Covered (n : ℕ) : Prop := ∀ j, 0 < j → j ≤ n → Good j

def verify (n : ℕ) : List Row → Bool
  | [] => true
  | r::rs => validRow (n+1) r && verify (n+1) rs

theorem start : Covered 0 := by intro j h h'; omega

theorem advance {n : ℕ} (rs : List Row) (hc : Covered n)
    (hv : verify n rs = true) : Covered (n+rs.length) := by
  induction rs generalizing n with
  | nil => exact hc
  | cons r rs ih =>
    simp only [verify,Bool.and_eq_true] at hv
    have hs : Covered (n+1) := by
      intro j hj hle
      by_cases he : j=n+1
      · exact he ▸ good_of_row _ r hv.1
      · exact hc j hj (by omega)
    simpa [List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih hs hv.2


def d2 : List ℕ := [1]

def d4 : List ℕ := [1,2]

def d6 : List ℕ := [1,2,3]

def d8 : List ℕ := [1,2,4]

def d12 : List ℕ := [1,2,3,4,6]

def d18 : List ℕ := [1,2,3,6,9]

def d16 : List ℕ := [1,2,4,8]

def d20 : List ℕ := [1,2,4,5,10]

def d30 : List ℕ := [1,2,3,5,6,10,15]

def d28 : List ℕ := [1,2,4,7,14]

def d32 : List ℕ := [1,2,4,8,16]

def d42 : List ℕ := [1,2,3,6,7,14,21]

def d40 : List ℕ := [1,2,4,5,8,10,20]

def d60 : List ℕ := [1,2,3,4,5,6,10,12,15,20]

def d72 : List ℕ := [1,2,3,4,6,8,9,12,18,24]

def d78 : List ℕ := [1,2,3,6,13,26,39]

def d80 : List ℕ := [1,2,4,5,8,10,16,20,40]

def d88 : List ℕ := [1,2,4,8,11,22,44]

def d90 : List ℕ := [1,2,3,5,6,9,10,15,18,30]

def d108 : List ℕ := [1,2,3,4,6,9,12,18,27,36]

def d126 : List ℕ := [1,2,3,6,7,9,14,18,21,42,63]

def d128 : List ℕ := [1,2,4,8,16,32,64]

def d150 : List ℕ := [1,2,3,5,6,10,15,25,30,50,75]

def d180 : List ℕ := [1,2,3,4,5,6,9,10,12,15,18,20,30,36,45]

def d192 : List ℕ := [1,2,3,4,6,8,12,16,24,32,48,64]

def d198 : List ℕ := [1,2,3,6,9,11,18,22,33,66,99]

def d228 : List ℕ := [1,2,3,4,6,12,19,38,57,76,114]

def d200 : List ℕ := [1,2,4,5,8,10,20,25,40,50,100]

def d240 : List ℕ := [1,2,3,4,5,6,8,10,12,15,16,20,24,30,40,48]

def d270 : List ℕ := [1,2,3,5,6,9,10,15,18,27,30,45,54,90]

def d272 : List ℕ := [1,2,4,8,16,17,34,68,136]

def d196 : List ℕ := [1,2,4,7,14,28,49,98]

def d312 : List ℕ := [1,2,3,4,6,8,12,13,24,26,39,52,78,104]

def d306 : List ℕ := [1,2,3,6,9,17,18,34,51,102,153]

def d308 : List ℕ := [1,2,4,7,11,14,22,28,44,77,154]

def d348 : List ℕ := [1,2,3,4,6,12,29,58,87,116,174]

def d378 : List ℕ := [1,2,3,6,7,9,14,18,21,27,42,54,63,126]

def d380 : List ℕ := [1,2,4,5,10,19,20,38,76,95,190]

def d420 : List ℕ := [1,2,3,4,5,6,7,10,12,14,15,20,21,28,30,35,42,60,70,84]

def d432 : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,27,36,48,54,72,108]

def d448 : List ℕ := [1,2,4,7,8,14,16,28,32,56,64,112,224]

def d450 : List ℕ := [1,2,3,5,6,9,10,15,18,25,30,45,50,75,90,150]

def d462 : List ℕ := [1,2,3,6,7,11,14,21,22,33,42,66,77,154,231]

def d464 : List ℕ := [1,2,4,8,16,29,58,116,232]

def d522 : List ℕ := [1,2,3,6,9,18,29,58,87,174,261]

def d460 : List ℕ := [1,2,4,5,10,20,23,46,92,115,230]

def d570 : List ℕ := [1,2,3,5,6,10,15,19,30,38,57,95,114,190]

def d520 : List ℕ := [1,2,4,5,8,10,13,20,26,40,52,65,104,130,260]

def d600 : List ℕ := [1,2,3,4,5,6,8,10,12,15,20,24,25,30,40,50,60,75,100,120]

def d660 : List ℕ := [1,2,3,4,5,6,10,11,12,15,20,22,30,33,44,55,60,66,110,132,165]

def d700 : List ℕ := [1,2,4,5,7,10,14,20,25,28,35,50,70,100,140,175,350]

def d702 : List ℕ := [1,2,3,6,9,13,18,26,27,39,54,78,117,234,351]

def d726 : List ℕ := [1,2,3,6,11,22,33,66,121,242,363]

def d728 : List ℕ := [1,2,4,7,8,13,14,26,28,52,56,91,104,182,364]

def d810 : List ℕ := [1,2,3,5,6,9,10,15,18,27,30,45,54,81,90,135,162,270]

def d812 : List ℕ := [1,2,4,7,14,28,29,58,116,203,406]

def d828 : List ℕ := [1,2,3,4,6,9,12,18,23,36,46,69,92,138,207,276]

def d858 : List ℕ := [1,2,3,6,11,13,22,26,33,39,66,78,143,286,429]

def d882 : List ℕ := [1,2,3,6,7,9,14,18,21,42,49,63,98,126,147,294]

def d928 : List ℕ := [1,2,4,8,16,29,32,58,116,232,464]

def d930 : List ℕ := [1,2,3,5,6,10,15,30,31,62,93,155,186,310,465]

def d966 : List ℕ := [1,2,3,6,7,14,21,23,42,46,69,138,161,322,483]

def d968 : List ℕ := [1,2,4,8,11,22,44,88,121,242,484]

def d880 : List ℕ := [1,2,4,5,8,10,11,16,20,22,40,44,55,80,88,110,176,220]

def d990 : List ℕ := [1,2,3,5,6,9,10,11,15,18,22,30,33,45,55,66,90,99,110,165,198]

def d992 : List ℕ := [1,2,4,8,16,31,32,62,124,248,496]

def d1020 : List ℕ := [1,2,3,4,5,6,10,12,15,17,20,30,34,51,60,68,85,102,170,204,255]

def d1032 : List ℕ := [1,2,3,4,6,8,12,24,43,86,129,172,258,344]

def d1050 : List ℕ := [1,2,3,5,6,7,10,14,15,21,25,30,35,42,50,70,75,105,150,175,210]

def d860 : List ℕ := [1,2,4,5,10,20,43,86,172,215,430]

def d1092 : List ℕ := [1,2,3,4,6,7,12,13,14,21,26,28,39,42,52,78,84,91,156,182,273]

def d1152 : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,32,36,48,64,72,96,128,144,192,288]

def d1216 : List ℕ := [1,2,4,8,16,19,32,38,64,76,152,304,608]

def d1218 : List ℕ := [1,2,3,6,7,14,21,29,42,58,87,174,203,406,609]

def d1230 : List ℕ := [1,2,3,5,6,10,15,30,41,82,123,205,246,410,615]

def d918 : List ℕ := [1,2,3,6,9,17,18,27,34,51,54,102,153,306,459]

def d920 : List ℕ := [1,2,4,5,8,10,20,23,40,46,92,115,184,230,460]

def d1290 : List ℕ := [1,2,3,5,6,10,15,30,43,86,129,215,258,430,645]

def d1302 : List ℕ := [1,2,3,6,7,14,21,31,42,62,93,186,217,434,651]

def d1320 : List ℕ := [1,2,3,4,5,6,8,10,11,12,15,20,22,24,30,33,40,44,55,60,66,88,110,120,132,165,220,264]

def d1300 : List ℕ := [1,2,4,5,10,13,20,25,26,50,52,65,100,130,260,325,650]

def d1408 : List ℕ := [1,2,4,8,11,16,22,32,44,64,88,128,176,352,704]

def d1410 : List ℕ := [1,2,3,5,6,10,15,30,47,94,141,235,282,470,705]

def d1428 : List ℕ := [1,2,3,4,6,7,12,14,17,21,28,34,42,51,68,84,102,119,204,238,357,476]

def d1288 : List ℕ := [1,2,4,7,8,14,23,28,46,56,92,161,184,322,644]

def d1452 : List ℕ := [1,2,3,4,6,11,12,22,33,44,66,121,132,242,363,484]

def d1470 : List ℕ := [1,2,3,5,6,7,10,14,15,21,30,35,42,49,70,98,105,147,210,245,294,490]

def d1472 : List ℕ := [1,2,4,8,16,23,32,46,64,92,184,368,736]

def d1482 : List ℕ := [1,2,3,6,13,19,26,38,39,57,78,114,247,494,741]

def d1488 : List ℕ := [1,2,3,4,6,8,12,16,24,31,48,62,93,124,186,248,372,496]

def d1484 : List ℕ := [1,2,4,7,14,28,53,106,212,371,742]

def d1232 : List ℕ := [1,2,4,7,8,11,14,16,22,28,44,56,77,88,112,154,176,308,616]

def d1620 : List ℕ := [1,2,3,4,5,6,9,10,12,15,18,20,27,30,36,45,54,60,81,90,108,135,162,180,270,324]

def d1480 : List ℕ := [1,2,4,5,8,10,20,37,40,74,148,185,296,370,740]

def d1722 : List ℕ := [1,2,3,6,7,14,21,41,42,82,123,246,287,574,861]

def d1566 : List ℕ := [1,2,3,6,9,18,27,29,54,58,87,174,261,522,783]

def d1568 : List ℕ := [1,2,4,7,8,14,16,28,32,49,56,98,112,196,224,392,784]

def d1872 : List ℕ := [1,2,3,4,6,8,9,12,13,16,18,24,26,36,39,48,52,72,78,104,117,144,156,208,234,312,468]

def d1888 : List ℕ := [1,2,4,8,16,32,59,118,236,472,944]

def d1890 : List ℕ := [1,2,3,5,6,7,9,10,14,15,18,21,27,30,35,42,45,54,63,70,90,105,126,135,189,210,270,315]

def d1932 : List ℕ := [1,2,3,4,6,7,12,14,21,23,28,42,46,69,84,92,138,161,276,322,483,644]

def d1950 : List ℕ := [1,2,3,5,6,10,13,15,25,26,30,39,50,65,75,78,130,150,195,325,390,650]

def d1998 : List ℕ := [1,2,3,6,9,18,27,37,54,74,111,222,333,666,999]

def d2028 : List ℕ := [1,2,3,4,6,12,13,26,39,52,78,156,169,338,507,676]

def d2088 : List ℕ := [1,2,3,4,6,8,9,12,18,24,29,36,58,72,87,116,174,232,261,348,522,696]

def d2112 : List ℕ := [1,2,3,4,6,8,11,12,16,22,24,32,33,44,48,64,66,88,96,132,176,192,264,352,528]

def d2130 : List ℕ := [1,2,3,5,6,10,15,30,71,142,213,355,426,710,1065]

def d2142 : List ℕ := [1,2,3,6,7,9,14,17,18,21,34,42,51,63,102,119,126,153,238,306,357,714]

def d2268 : List ℕ := [1,2,3,4,6,7,9,12,14,18,21,27,28,36,42,54,63,81,84,108,126,162,189,252,324,378,567]

def d2128 : List ℕ := [1,2,4,7,8,14,16,19,28,38,56,76,112,133,152,266,304,532,1064]

def d2310 : List ℕ := [1,2,3,5,6,7,10,11,14,15,21,22,30,33,35,42,55,66,70,77,105,110,154,165,210,231,330,385,462]

def d2340 : List ℕ := [1,2,3,4,5,6,9,10,12,13,15,18,20,26,30,36,39,45,52,60,65,78,90,117,130,156,180,195,234,260,390,468]

def d2392 : List ℕ := [1,2,4,8,13,23,26,46,52,92,104,184,299,598,1196]

def d2394 : List ℕ := [1,2,3,6,7,9,14,18,19,21,38,42,57,63,114,126,133,171,266,342,399,798]

def d2440 : List ℕ := [1,2,4,5,8,10,20,40,61,122,244,305,488,610,1220]

def d2442 : List ℕ := [1,2,3,6,11,22,33,37,66,74,111,222,407,814,1221]

def d2550 : List ℕ := [1,2,3,5,6,10,15,17,25,30,34,50,51,75,85,102,150,170,255,425,510,850]

def d2592 : List ℕ := [1,2,3,4,6,8,9,12,16,18,24,27,32,36,48,54,72,81,96,108,144,162,216,288,324,432,648]

def d2548 : List ℕ := [1,2,4,7,13,14,26,28,49,52,91,98,182,196,364,637,1274]

def d2688 : List ℕ := [1,2,3,4,6,7,8,12,14,16,21,24,28,32,42,48,56,64,84,96,112,128,168,192,224,336,384,448,672]

def d2730 : List ℕ := [1,2,3,5,6,7,10,13,14,15,21,26,30,35,39,42,65,70,78,91,105,130,182,195,210,273,390,455,546]

def d2752 : List ℕ := [1,2,4,8,16,32,43,64,86,172,344,688,1376]

def d2754 : List ℕ := [1,2,3,6,9,17,18,27,34,51,54,81,102,153,162,306,459,918,1377]

def d1952 : List ℕ := [1,2,4,8,16,32,61,122,244,488,976]

def d2790 : List ℕ := [1,2,3,5,6,9,10,15,18,30,31,45,62,90,93,155,186,279,310,465,558,930]

def d2000 : List ℕ := [1,2,4,5,8,10,16,20,25,40,50,80,100,125,200,250,400,500,1000]

def d2860 : List ℕ := [1,2,4,5,10,11,13,20,22,26,44,52,55,65,110,130,143,220,260,286,572,715,1430]

def d2862 : List ℕ := [1,2,3,6,9,18,27,53,54,106,159,318,477,954,1431]

def d1720 : List ℕ := [1,2,4,5,8,10,20,40,43,86,172,215,344,430,860]

def d2970 : List ℕ := [1,2,3,5,6,9,10,11,15,18,22,27,30,33,45,54,55,66,90,99,110,135,165,198,270,297,330,495,594]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block24 : Covered 24 := advance
  [⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨0,0,0,[],[],[]⟩,⟨3,4,1,d2,d4,d4⟩,⟨0,0,0,[],[],[]⟩,⟨3,6,1,d2,d4,d6⟩,⟨3,4,1,d2,d4,d4⟩,⟨5,6,1,d4,d6,d6⟩,⟨3,6,1,d2,d4,d6⟩,⟨7,6,1,d6,d8,d6⟩,⟨5,4,1,d4,d6,d4⟩,⟨3,12,1,d2,d4,d12⟩,⟨5,6,1,d4,d6,d6⟩,⟨5,12,1,d4,d6,d12⟩,⟨3,12,1,d2,d4,d12⟩,⟨7,12,1,d6,d8,d12⟩,⟨7,6,1,d6,d8,d6⟩,⟨3,18,1,d2,d4,d18⟩,⟨5,12,1,d4,d6,d12⟩] start (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block48 : Covered 48 := advance
  [⟨5,18,1,d4,d6,d18⟩,⟨3,18,1,d2,d4,d18⟩,⟨7,18,1,d6,d8,d18⟩,⟨7,12,1,d6,d8,d12⟩,⟨7,18,2,d6,d8,d18⟩,⟨5,18,1,d4,d6,d18⟩,⟨17,12,1,d16,d18,d12⟩,⟨5,18,2,d4,d6,d18⟩,⟨19,12,1,d18,d20,d12⟩,⟨7,18,1,d6,d8,d18⟩,⟨3,30,1,d2,d4,d30⟩,⟨7,18,2,d6,d8,d18⟩,⟨5,30,1,d4,d6,d30⟩,⟨3,30,1,d2,d4,d30⟩,⟨7,30,1,d6,d8,d30⟩,⟨17,4,1,d16,d18,d4⟩,⟨7,30,2,d6,d8,d30⟩,⟨5,30,1,d4,d6,d30⟩,⟨29,12,1,d28,d30,d12⟩,⟨19,4,1,d18,d20,d4⟩,⟨31,12,1,d30,d32,d12⟩,⟨7,30,1,d6,d8,d30⟩,⟨3,42,1,d2,d4,d42⟩,⟨17,12,1,d16,d18,d12⟩] block24 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block72 : Covered 72 := advance
  [⟨5,42,1,d4,d6,d42⟩,⟨3,42,1,d2,d4,d42⟩,⟨7,42,1,d6,d8,d42⟩,⟨19,12,1,d18,d20,d12⟩,⟨7,42,2,d6,d8,d42⟩,⟨5,42,1,d4,d6,d42⟩,⟨41,12,1,d40,d42,d12⟩,⟨5,42,2,d4,d6,d42⟩,⟨41,12,2,d40,d42,d12⟩,⟨7,42,1,d6,d8,d42⟩,⟨31,12,4,d30,d32,d12⟩,⟨7,42,2,d6,d8,d42⟩,⟨17,42,1,d16,d18,d42⟩,⟨17,12,4,d16,d18,d12⟩,⟨19,42,1,d18,d20,d42⟩,⟨29,4,1,d28,d30,d4⟩,⟨3,60,1,d2,d4,d60⟩,⟨17,30,1,d16,d18,d30⟩,⟨5,60,1,d4,d6,d60⟩,⟨3,60,1,d2,d4,d60⟩,⟨7,60,1,d6,d8,d60⟩,⟨19,30,1,d18,d20,d30⟩,⟨7,60,2,d6,d8,d60⟩,⟨5,60,1,d4,d6,d60⟩] block48 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block96 : Covered 96 := advance
  [⟨29,42,1,d28,d30,d42⟩,⟨5,60,2,d4,d6,d60⟩,⟨31,42,1,d30,d32,d42⟩,⟨7,60,1,d6,d8,d60⟩,⟨3,72,1,d2,d4,d72⟩,⟨17,42,1,d16,d18,d42⟩,⟨5,72,1,d4,d6,d72⟩,⟨3,72,1,d2,d4,d72⟩,⟨7,72,1,d6,d8,d72⟩,⟨19,42,1,d18,d20,d42⟩,⟨7,72,2,d6,d8,d72⟩,⟨5,72,1,d4,d6,d72⟩,⟨41,42,1,d40,d42,d42⟩,⟨5,72,2,d4,d6,d72⟩,⟨79,6,1,d78,d80,d6⟩,⟨7,72,1,d6,d8,d72⟩,⟨79,6,2,d78,d80,d6⟩,⟨29,30,1,d28,d30,d30⟩,⟨17,72,1,d16,d18,d72⟩,⟨29,30,2,d28,d30,d30⟩,⟨19,72,1,d18,d20,d72⟩,⟨31,30,1,d30,d32,d30⟩,⟨89,4,1,d88,d90,d4⟩,⟨17,60,1,d16,d18,d60⟩] block72 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block120 : Covered 120 := advance
  [⟨89,6,1,d88,d90,d6⟩,⟨17,60,2,d16,d18,d60⟩,⟨79,18,1,d78,d80,d18⟩,⟨19,60,1,d18,d20,d60⟩,⟨79,18,2,d78,d80,d18⟩,⟨29,42,1,d28,d30,d42⟩,⟨29,72,1,d28,d30,d72⟩,⟨29,42,2,d28,d30,d42⟩,⟨31,72,1,d30,d32,d72⟩,⟨31,42,1,d30,d32,d42⟩,⟨31,72,2,d30,d32,d72⟩,⟨17,72,1,d16,d18,d72⟩,⟨89,18,1,d88,d90,d18⟩,⟨17,72,2,d16,d18,d72⟩,⟨79,30,1,d78,d80,d30⟩,⟨19,72,1,d18,d20,d72⟩,⟨3,108,1,d2,d4,d108⟩,⟨41,30,1,d40,d42,d30⟩,⟨5,108,1,d4,d6,d108⟩,⟨3,108,1,d2,d4,d108⟩,⟨7,108,1,d6,d8,d108⟩,⟨3,108,2,d2,d4,d108⟩,⟨7,108,2,d6,d8,d108⟩,⟨5,108,1,d4,d6,d108⟩] block96 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block144 : Covered 144 := advance
  [⟨89,30,1,d88,d90,d30⟩,⟨5,108,2,d4,d6,d108⟩,⟨79,42,1,d78,d80,d42⟩,⟨7,108,1,d6,d8,d108⟩,⟨79,42,2,d78,d80,d42⟩,⟨41,42,1,d40,d42,d42⟩,⟨17,108,1,d16,d18,d108⟩,⟨41,42,2,d40,d42,d42⟩,⟨19,108,1,d18,d20,d108⟩,⟨7,108,3,d6,d8,d108⟩,⟨19,108,2,d18,d20,d108⟩,⟨29,72,1,d28,d30,d72⟩,⟨89,42,1,d88,d90,d42⟩,⟨29,72,2,d28,d30,d72⟩,⟨127,6,1,d126,d128,d6⟩,⟨31,72,1,d30,d32,d72⟩,⟨127,6,2,d126,d128,d6⟩,⟨31,72,2,d30,d32,d72⟩,⟨29,108,1,d28,d30,d108⟩,⟨41,42,4,d40,d42,d42⟩,⟨31,108,1,d30,d32,d108⟩,⟨31,72,3,d30,d32,d72⟩,⟨31,108,2,d30,d32,d108⟩,⟨17,108,1,d16,d18,d108⟩] block120 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block168 : Covered 168 := advance
  [⟨29,108,3,d28,d30,d108⟩,⟨17,108,2,d16,d18,d108⟩,⟨127,18,1,d126,d128,d18⟩,⟨19,108,1,d18,d20,d108⟩,⟨127,18,2,d126,d128,d18⟩,⟨19,108,2,d18,d20,d108⟩,⟨41,108,1,d40,d42,d108⟩,⟨29,30,6,d28,d30,d30⟩,⟨79,72,1,d78,d80,d72⟩,⟨19,108,3,d18,d20,d108⟩,⟨3,150,1,d2,d4,d150⟩,⟨41,72,1,d40,d42,d72⟩,⟨5,150,1,d4,d6,d150⟩,⟨3,150,1,d2,d4,d150⟩,⟨7,150,1,d6,d8,d150⟩,⟨3,150,2,d2,d4,d150⟩,⟨7,150,2,d6,d8,d150⟩,⟨5,150,1,d4,d6,d150⟩,⟨89,72,1,d88,d90,d72⟩,⟨79,4,1,d78,d80,d4⟩,⟨89,72,2,d88,d90,d72⟩,⟨7,150,1,d6,d8,d150⟩,⟨79,72,4,d78,d80,d72⟩,⟨29,108,1,d28,d30,d108⟩] block144 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block192 : Covered 192 := advance
  [⟨17,150,1,d16,d18,d150⟩,⟨29,108,2,d28,d30,d108⟩,⟨19,150,1,d18,d20,d150⟩,⟨31,108,1,d30,d32,d108⟩,⟨19,150,2,d18,d20,d150⟩,⟨31,108,2,d30,d32,d108⟩,⟨17,150,3,d16,d18,d150⟩,⟨5,150,4,d4,d6,d150⟩,⟨19,150,3,d18,d20,d150⟩,⟨79,18,1,d78,d80,d18⟩,⟨7,108,6,d6,d8,d108⟩,⟨79,18,2,d78,d80,d18⟩,⟨29,150,1,d28,d30,d150⟩,⟨29,108,4,d28,d30,d108⟩,⟨31,150,1,d30,d32,d150⟩,⟨89,4,1,d88,d90,d4⟩,⟨3,180,1,d2,d4,d180⟩,⟨17,150,1,d16,d18,d150⟩,⟨5,180,1,d4,d6,d180⟩,⟨3,180,1,d2,d4,d180⟩,⟨7,180,1,d6,d8,d180⟩,⟨19,150,1,d18,d20,d150⟩,⟨7,180,2,d6,d8,d180⟩,⟨5,180,1,d4,d6,d180⟩] block168 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block216 : Covered 216 := advance
  [⟨41,150,1,d40,d42,d150⟩,⟨5,180,2,d4,d6,d180⟩,⟨41,150,2,d40,d42,d150⟩,⟨7,180,1,d6,d8,d180⟩,⟨3,192,1,d2,d4,d192⟩,⟨89,18,1,d88,d90,d18⟩,⟨5,192,1,d4,d6,d192⟩,⟨3,192,1,d2,d4,d192⟩,⟨7,192,1,d6,d8,d192⟩,⟨79,42,1,d78,d80,d42⟩,⟨3,198,1,d2,d4,d198⟩,⟨5,192,1,d4,d6,d192⟩,⟨5,198,1,d4,d6,d198⟩,⟨3,198,1,d2,d4,d198⟩,⟨7,198,1,d6,d8,d198⟩,⟨7,192,1,d6,d8,d192⟩,⟨7,198,2,d6,d8,d198⟩,⟨5,198,1,d4,d6,d198⟩,⟨17,192,1,d16,d18,d192⟩,⟨5,198,2,d4,d6,d198⟩,⟨19,192,1,d18,d20,d192⟩,⟨7,198,1,d6,d8,d198⟩,⟨19,192,2,d18,d20,d192⟩,⟨17,180,1,d16,d18,d180⟩] block192 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block240 : Covered 240 := advance
  [⟨17,198,1,d16,d18,d198⟩,⟨17,180,2,d16,d18,d180⟩,⟨19,198,1,d18,d20,d198⟩,⟨19,180,1,d18,d20,d180⟩,⟨19,198,2,d18,d20,d198⟩,⟨89,42,1,d88,d90,d42⟩,⟨29,192,1,d28,d30,d192⟩,⟨89,42,2,d88,d90,d42⟩,⟨31,192,1,d30,d32,d192⟩,⟨19,180,3,d18,d20,d180⟩,⟨31,192,2,d30,d32,d192⟩,⟨17,192,1,d16,d18,d192⟩,⟨29,198,1,d28,d30,d198⟩,⟨17,192,2,d16,d18,d192⟩,⟨31,198,1,d30,d32,d198⟩,⟨19,192,1,d18,d20,d192⟩,⟨3,228,1,d2,d4,d228⟩,⟨17,198,1,d16,d18,d198⟩,⟨5,228,1,d4,d6,d228⟩,⟨3,228,1,d2,d4,d228⟩,⟨7,228,1,d6,d8,d228⟩,⟨19,198,1,d18,d20,d198⟩,⟨7,228,2,d6,d8,d228⟩,⟨5,228,1,d4,d6,d228⟩] block216 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block264 : Covered 264 := advance
  [⟨41,198,1,d40,d42,d198⟩,⟨5,228,2,d4,d6,d228⟩,⟨199,42,1,d198,d200,d42⟩,⟨7,228,1,d6,d8,d228⟩,⟨3,240,1,d2,d4,d240⟩,⟨7,228,2,d6,d8,d228⟩,⟨5,240,1,d4,d6,d240⟩,⟨3,240,1,d2,d4,d240⟩,⟨7,240,1,d6,d8,d240⟩,⟨3,240,2,d2,d4,d240⟩,⟨7,240,2,d6,d8,d240⟩,⟨5,240,1,d4,d6,d240⟩,⟨5,240,3,d4,d6,d240⟩,⟨5,240,2,d4,d6,d240⟩,⟨7,240,3,d6,d8,d240⟩,⟨7,240,1,d6,d8,d240⟩,⟨199,42,4,d198,d200,d42⟩,⟨29,198,1,d28,d30,d198⟩,⟨17,240,1,d16,d18,d240⟩,⟨127,4,1,d126,d128,d4⟩,⟨19,240,1,d18,d20,d240⟩,⟨31,198,1,d30,d32,d198⟩,⟨19,240,2,d18,d20,d240⟩,⟨17,228,1,d16,d18,d228⟩] block240 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block288 : Covered 288 := advance
  [⟨17,240,3,d16,d18,d240⟩,⟨17,228,2,d16,d18,d228⟩,⟨19,240,3,d18,d20,d240⟩,⟨19,228,1,d18,d20,d228⟩,⟨7,198,6,d6,d8,d198⟩,⟨19,228,2,d18,d20,d228⟩,⟨29,240,1,d28,d30,d240⟩,⟨29,198,4,d28,d30,d198⟩,⟨31,240,1,d30,d32,d240⟩,⟨127,18,1,d126,d128,d18⟩,⟨3,270,1,d2,d4,d270⟩,⟨17,240,1,d16,d18,d240⟩,⟨5,270,1,d4,d6,d270⟩,⟨3,270,1,d2,d4,d270⟩,⟨7,270,1,d6,d8,d270⟩,⟨19,240,1,d18,d20,d240⟩,⟨7,270,2,d6,d8,d270⟩,⟨5,270,1,d4,d6,d270⟩,⟨41,240,1,d40,d42,d240⟩,⟨5,270,2,d4,d6,d270⟩,⟨271,12,1,d270,d272,d12⟩,⟨7,270,1,d6,d8,d270⟩,⟨271,12,2,d270,d272,d12⟩,⟨29,228,1,d28,d30,d228⟩] block264 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block312 : Covered 312 := advance
  [⟨17,270,1,d16,d18,d270⟩,⟨29,228,2,d28,d30,d228⟩,⟨19,270,1,d18,d20,d270⟩,⟨31,228,1,d30,d32,d228⟩,⟨19,270,2,d18,d20,d270⟩,⟨31,228,2,d30,d32,d228⟩,⟨17,270,3,d16,d18,d270⟩,⟨5,270,4,d4,d6,d270⟩,⟨19,270,3,d18,d20,d270⟩,⟨127,42,1,d126,d128,d42⟩,⟨271,12,4,d270,d272,d12⟩,⟨29,240,1,d28,d30,d240⟩,⟨29,270,1,d28,d30,d270⟩,⟨29,240,2,d28,d30,d240⟩,⟨31,270,1,d30,d32,d270⟩,⟨31,240,1,d30,d32,d240⟩,⟨31,270,2,d30,d32,d270⟩,⟨17,270,1,d16,d18,d270⟩,⟨197,108,1,d196,d198,d108⟩,⟨17,270,2,d16,d18,d270⟩,⟨79,228,1,d78,d80,d228⟩,⟨19,270,1,d18,d20,d270⟩,⟨79,228,2,d78,d80,d228⟩,⟨41,228,1,d40,d42,d228⟩] block288 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block336 : Covered 336 := advance
  [⟨41,270,1,d40,d42,d270⟩,⟨41,228,2,d40,d42,d228⟩,⟨271,42,1,d270,d272,d42⟩,⟨127,60,1,d126,d128,d60⟩,⟨3,312,1,d2,d4,d312⟩,⟨127,60,2,d126,d128,d60⟩,⟨5,312,1,d4,d6,d312⟩,⟨3,312,1,d2,d4,d312⟩,⟨7,312,1,d6,d8,d312⟩,⟨3,312,2,d2,d4,d312⟩,⟨7,312,2,d6,d8,d312⟩,⟨5,312,1,d4,d6,d312⟩,⟨5,312,3,d4,d6,d312⟩,⟨5,312,2,d4,d6,d312⟩,⟨127,198,1,d126,d128,d198⟩,⟨7,312,1,d6,d8,d312⟩,⟨127,198,2,d126,d128,d198⟩,⟨29,270,1,d28,d30,d270⟩,⟨17,312,1,d16,d18,d312⟩,⟨29,270,2,d28,d30,d270⟩,⟨19,312,1,d18,d20,d312⟩,⟨31,270,1,d30,d32,d270⟩,⟨19,312,2,d18,d20,d312⟩,⟨31,270,2,d30,d32,d270⟩] block312 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block360 : Covered 360 := advance
  [⟨17,312,3,d16,d18,d312⟩,⟨5,312,4,d4,d6,d312⟩,⟨307,30,1,d306,d308,d30⟩,⟨79,180,1,d78,d80,d180⟩,⟨307,30,2,d306,d308,d30⟩,⟨79,180,2,d78,d80,d180⟩,⟨29,312,1,d28,d30,d312⟩,⟨29,270,4,d28,d30,d270⟩,⟨31,312,1,d30,d32,d312⟩,⟨79,180,3,d78,d80,d180⟩,⟨31,312,2,d30,d32,d312⟩,⟨17,312,1,d16,d18,d312⟩,⟨197,150,1,d196,d198,d150⟩,⟨17,312,2,d16,d18,d312⟩,⟨79,270,1,d78,d80,d270⟩,⟨19,312,1,d18,d20,d312⟩,⟨3,348,1,d2,d4,d348⟩,⟨41,270,1,d40,d42,d270⟩,⟨5,348,1,d4,d6,d348⟩,⟨3,348,1,d2,d4,d348⟩,⟨7,348,1,d6,d8,d348⟩,⟨79,198,1,d78,d80,d198⟩,⟨7,348,2,d6,d8,d348⟩,⟨5,348,1,d4,d6,d348⟩] block336 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block384 : Covered 384 := advance
  [⟨89,270,1,d88,d90,d270⟩,⟨5,348,2,d4,d6,d348⟩,⟨89,270,2,d88,d90,d270⟩,⟨7,348,1,d6,d8,d348⟩,⟨79,270,4,d78,d80,d270⟩,⟨7,348,2,d6,d8,d348⟩,⟨17,348,1,d16,d18,d348⟩,⟨41,270,4,d40,d42,d270⟩,⟨19,348,1,d18,d20,d348⟩,⟨7,348,3,d6,d8,d348⟩,⟨19,348,2,d18,d20,d348⟩,⟨29,312,1,d28,d30,d312⟩,⟨17,348,3,d16,d18,d348⟩,⟨29,312,2,d28,d30,d312⟩,⟨19,348,3,d18,d20,d348⟩,⟨31,312,1,d30,d32,d312⟩,⟨271,42,6,d270,d272,d42⟩,⟨89,198,1,d88,d90,d198⟩,⟨29,348,1,d28,d30,d348⟩,⟨89,198,2,d88,d90,d198⟩,⟨31,348,1,d30,d32,d348⟩,⟨31,312,3,d30,d32,d312⟩,⟨31,348,2,d30,d32,d348⟩,⟨17,348,1,d16,d18,d348⟩] block360 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block408 : Covered 408 := advance
  [⟨379,4,1,d378,d380,d4⟩,⟨17,348,2,d16,d18,d348⟩,⟨379,6,1,d378,d380,d6⟩,⟨19,348,1,d18,d20,d348⟩,⟨379,6,2,d378,d380,d6⟩,⟨19,348,2,d18,d20,d348⟩,⟨41,348,1,d40,d42,d348⟩,⟨89,198,4,d88,d90,d198⟩,⟨79,312,1,d78,d80,d312⟩,⟨19,348,3,d18,d20,d348⟩,⟨79,312,2,d78,d80,d312⟩,⟨41,312,1,d40,d42,d312⟩,⟨197,198,1,d196,d198,d198⟩,⟨41,312,2,d40,d42,d312⟩,⟨127,270,1,d126,d128,d270⟩,⟨79,240,1,d78,d80,d240⟩,⟨127,270,2,d126,d128,d270⟩,⟨197,6,1,d196,d198,d6⟩,⟨89,312,1,d88,d90,d312⟩,⟨199,4,1,d198,d200,d4⟩,⟨89,312,2,d88,d90,d312⟩,⟨127,150,1,d126,d128,d150⟩,⟨79,312,4,d78,d80,d312⟩,⟨29,348,1,d28,d30,d348⟩] block384 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block432 : Covered 432 := advance
  [⟨89,312,3,d88,d90,d312⟩,⟨29,348,2,d28,d30,d348⟩,⟨379,30,1,d378,d380,d30⟩,⟨31,348,1,d30,d32,d348⟩,⟨379,30,2,d378,d380,d30⟩,⟨197,18,1,d196,d198,d18⟩,⟨379,4,5,d378,d380,d4⟩,⟨197,18,2,d196,d198,d18⟩,⟨307,108,1,d306,d308,d108⟩,⟨199,18,1,d198,d200,d18⟩,⟨307,108,2,d306,d308,d108⟩,⟨89,240,1,d88,d90,d240⟩,⟨41,348,5,d40,d42,d348⟩,⟨89,240,2,d88,d90,d240⟩,⟨271,150,1,d270,d272,d150⟩,⟨199,18,3,d198,d200,d18⟩,⟨3,420,1,d2,d4,d420⟩,⟨197,30,1,d196,d198,d30⟩,⟨5,420,1,d4,d6,d420⟩,⟨3,420,1,d2,d4,d420⟩,⟨7,420,1,d6,d8,d420⟩,⟨79,270,1,d78,d80,d270⟩,⟨7,420,2,d6,d8,d420⟩,⟨5,420,1,d4,d6,d420⟩] block408 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block456 : Covered 456 := advance
  [⟨5,420,3,d4,d6,d420⟩,⟨5,420,2,d4,d6,d420⟩,⟨7,420,3,d6,d8,d420⟩,⟨7,420,1,d6,d8,d420⟩,⟨3,432,1,d2,d4,d432⟩,⟨197,42,1,d196,d198,d42⟩,⟨5,432,1,d4,d6,d432⟩,⟨3,432,1,d2,d4,d432⟩,⟨7,432,1,d6,d8,d432⟩,⟨199,42,1,d198,d200,d42⟩,⟨7,432,2,d6,d8,d432⟩,⟨5,432,1,d4,d6,d432⟩,⟨5,432,3,d4,d6,d432⟩,⟨5,432,2,d4,d6,d432⟩,⟨7,432,3,d6,d8,d432⟩,⟨7,432,1,d6,d8,d432⟩,⟨379,6,6,d378,d380,d6⟩,⟨89,270,1,d88,d90,d270⟩,⟨17,432,1,d16,d18,d432⟩,⟨89,270,2,d88,d90,d270⟩,⟨19,432,1,d18,d20,d432⟩,⟨127,198,1,d126,d128,d198⟩,⟨449,4,1,d448,d450,d4⟩,⟨17,420,1,d16,d18,d420⟩] block432 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block480 : Covered 480 := advance
  [⟨449,6,1,d448,d450,d6⟩,⟨17,420,2,d16,d18,d420⟩,⟨307,150,1,d306,d308,d150⟩,⟨19,420,1,d18,d20,d420⟩,⟨307,150,2,d306,d308,d150⟩,⟨19,420,2,d18,d20,d420⟩,⟨29,432,1,d28,d30,d432⟩,⟨89,270,4,d88,d90,d270⟩,⟨31,432,1,d30,d32,d432⟩,⟨19,420,3,d18,d20,d420⟩,⟨3,462,1,d2,d4,d462⟩,⟨17,432,1,d16,d18,d432⟩,⟨5,462,1,d4,d6,d462⟩,⟨3,462,1,d2,d4,d462⟩,⟨7,462,1,d6,d8,d462⟩,⟨19,432,1,d18,d20,d432⟩,⟨7,462,2,d6,d8,d462⟩,⟨5,462,1,d4,d6,d462⟩,⟨41,432,1,d40,d42,d432⟩,⟨5,462,2,d4,d6,d462⟩,⟨127,348,1,d126,d128,d348⟩,⟨7,462,1,d6,d8,d462⟩,⟨127,348,2,d126,d128,d348⟩,⟨29,420,1,d28,d30,d420⟩] block456 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block504 : Covered 504 := advance
  [⟨17,462,1,d16,d18,d462⟩,⟨29,420,2,d28,d30,d420⟩,⟨19,462,1,d18,d20,d462⟩,⟨31,420,1,d30,d32,d420⟩,⟨19,462,2,d18,d20,d462⟩,⟨31,420,2,d30,d32,d420⟩,⟨17,462,3,d16,d18,d462⟩,⟨5,462,4,d4,d6,d462⟩,⟨307,180,1,d306,d308,d180⟩,⟨31,420,3,d30,d32,d420⟩,⟨307,180,2,d306,d308,d180⟩,⟨29,432,1,d28,d30,d432⟩,⟨29,462,1,d28,d30,d462⟩,⟨29,432,2,d28,d30,d432⟩,⟨31,462,1,d30,d32,d462⟩,⟨31,432,1,d30,d32,d432⟩,⟨31,462,2,d30,d32,d462⟩,⟨17,462,1,d16,d18,d462⟩,⟨29,462,3,d28,d30,d462⟩,⟨17,462,2,d16,d18,d462⟩,⟨79,420,1,d78,d80,d420⟩,⟨19,462,1,d18,d20,d462⟩,⟨79,420,2,d78,d80,d420⟩,⟨41,420,1,d40,d42,d420⟩] block480 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block528 : Covered 528 := advance
  [⟨41,462,1,d40,d42,d462⟩,⟨41,420,2,d40,d42,d420⟩,⟨307,198,1,d306,d308,d198⟩,⟨79,348,1,d78,d80,d348⟩,⟨307,198,2,d306,d308,d198⟩,⟨79,348,2,d78,d80,d348⟩,⟨89,420,1,d88,d90,d420⟩,⟨17,462,4,d16,d18,d462⟩,⟨79,432,1,d78,d80,d432⟩,⟨79,348,3,d78,d80,d348⟩,⟨79,432,2,d78,d80,d432⟩,⟨41,432,1,d40,d42,d432⟩,⟨89,420,3,d88,d90,d420⟩,⟨41,432,2,d40,d42,d432⟩,⟨79,432,3,d78,d80,d432⟩,⟨0,0,0,[],[],[]⟩,⟨307,198,4,d306,d308,d198⟩,⟨29,462,1,d28,d30,d462⟩,⟨89,432,1,d88,d90,d432⟩,⟨29,462,2,d28,d30,d462⟩,⟨463,60,1,d462,d464,d60⟩,⟨31,462,1,d30,d32,d462⟩,⟨3,522,1,d2,d4,d522⟩,⟨89,348,1,d88,d90,d348⟩] block504 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block552 : Covered 552 := advance
  [⟨5,522,1,d4,d6,d522⟩,⟨3,522,1,d2,d4,d522⟩,⟨7,522,1,d6,d8,d522⟩,⟨3,522,2,d2,d4,d522⟩,⟨7,522,2,d6,d8,d522⟩,⟨5,522,1,d4,d6,d522⟩,⟨461,72,1,d460,d462,d72⟩,⟨5,522,2,d4,d6,d522⟩,⟨307,228,1,d306,d308,d228⟩,⟨7,522,1,d6,d8,d522⟩,⟨307,228,2,d306,d308,d228⟩,⟨7,522,2,d6,d8,d522⟩,⟨17,522,1,d16,d18,d522⟩,⟨89,348,4,d88,d90,d348⟩,⟨19,522,1,d18,d20,d522⟩,⟨7,522,3,d6,d8,d522⟩,⟨19,522,2,d18,d20,d522⟩,⟨41,462,1,d40,d42,d462⟩,⟨197,348,1,d196,d198,d348⟩,⟨271,4,1,d270,d272,d4⟩,⟨127,420,1,d126,d128,d420⟩,⟨199,150,1,d198,d200,d150⟩,⟨127,420,2,d126,d128,d420⟩,⟨199,150,2,d198,d200,d150⟩] block528 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block576 : Covered 576 := advance
  [⟨29,522,1,d28,d30,d522⟩,⟨271,4,3,d270,d272,d4⟩,⟨31,522,1,d30,d32,d522⟩,⟨271,12,1,d270,d272,d12⟩,⟨31,522,2,d30,d32,d522⟩,⟨17,522,1,d16,d18,d522⟩,⟨449,108,1,d448,d450,d108⟩,⟨17,522,2,d16,d18,d522⟩,⟨127,432,1,d126,d128,d432⟩,⟨19,522,1,d18,d20,d522⟩,⟨127,432,2,d126,d128,d432⟩,⟨19,522,2,d18,d20,d522⟩,⟨41,522,1,d40,d42,d522⟩,⟨41,420,6,d40,d42,d420⟩,⟨41,522,2,d40,d42,d522⟩,⟨127,312,1,d126,d128,d312⟩,⟨31,522,4,d30,d32,d522⟩,⟨127,312,2,d126,d128,d312⟩,⟨461,108,1,d460,d462,d108⟩,⟨17,522,4,d16,d18,d522⟩,⟨379,192,1,d378,d380,d192⟩,⟨271,30,1,d270,d272,d30⟩,⟨3,570,1,d2,d4,d570⟩,⟨197,180,1,d196,d198,d180⟩] block552 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block600 : Covered 600 := advance
  [⟨5,570,1,d4,d6,d570⟩,⟨3,570,1,d2,d4,d570⟩,⟨7,570,1,d6,d8,d570⟩,⟨79,420,1,d78,d80,d420⟩,⟨7,570,2,d6,d8,d570⟩,⟨5,570,1,d4,d6,d570⟩,⟨521,60,1,d520,d522,d60⟩,⟨5,570,2,d4,d6,d570⟩,⟨271,312,1,d270,d272,d312⟩,⟨7,570,1,d6,d8,d570⟩,⟨271,312,2,d270,d272,d312⟩,⟨197,192,1,d196,d198,d192⟩,⟨17,570,1,d16,d18,d570⟩,⟨197,192,2,d196,d198,d192⟩,⟨19,570,1,d18,d20,d570⟩,⟨79,432,1,d78,d80,d432⟩,⟨19,570,2,d18,d20,d570⟩,⟨197,198,1,d196,d198,d198⟩,⟨521,72,1,d520,d522,d72⟩,⟨197,198,2,d196,d198,d198⟩,⟨521,72,2,d520,d522,d72⟩,⟨199,198,1,d198,d200,d198⟩,⟨271,312,4,d270,d272,d312⟩,⟨89,420,1,d88,d90,d420⟩] block576 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block624 : Covered 624 := advance
  [⟨29,570,1,d28,d30,d570⟩,⟨89,420,2,d88,d90,d420⟩,⟨31,570,1,d30,d32,d570⟩,⟨127,348,1,d126,d128,d348⟩,⟨3,600,1,d2,d4,d600⟩,⟨17,570,1,d16,d18,d570⟩,⟨5,600,1,d4,d6,d600⟩,⟨3,600,1,d2,d4,d600⟩,⟨7,600,1,d6,d8,d600⟩,⟨19,570,1,d18,d20,d570⟩,⟨7,600,2,d6,d8,d600⟩,⟨5,600,1,d4,d6,d600⟩,⟨41,570,1,d40,d42,d570⟩,⟨5,600,2,d4,d6,d600⟩,⟨463,150,1,d462,d464,d150⟩,⟨7,600,1,d6,d8,d600⟩,⟨463,150,2,d462,d464,d150⟩,⟨7,600,2,d6,d8,d600⟩,⟨17,600,1,d16,d18,d600⟩,⟨307,4,1,d306,d308,d4⟩,⟨19,600,1,d18,d20,d600⟩,⟨79,462,1,d78,d80,d462⟩,⟨19,600,2,d18,d20,d600⟩,⟨197,228,1,d196,d198,d228⟩] block600 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block648 : Covered 648 := advance
  [⟨17,600,3,d16,d18,d600⟩,⟨197,228,2,d196,d198,d228⟩,⟨19,600,3,d18,d20,d600⟩,⟨199,228,1,d198,d200,d228⟩,⟨463,150,4,d462,d464,d150⟩,⟨29,570,1,d28,d30,d570⟩,⟨29,600,1,d28,d30,d600⟩,⟨29,570,2,d28,d30,d570⟩,⟨31,600,1,d30,d32,d600⟩,⟨31,570,1,d30,d32,d570⟩,⟨31,600,2,d30,d32,d600⟩,⟨17,600,1,d16,d18,d600⟩,⟨29,600,3,d28,d30,d600⟩,⟨17,600,2,d16,d18,d600⟩,⟨31,600,3,d30,d32,d600⟩,⟨19,600,1,d18,d20,d600⟩,⟨7,570,6,d6,d8,d570⟩,⟨89,462,1,d88,d90,d462⟩,⟨41,600,1,d40,d42,d600⟩,⟨89,462,2,d88,d90,d462⟩,⟨463,180,1,d462,d464,d180⟩,⟨307,30,1,d306,d308,d30⟩,⟨463,180,2,d462,d464,d180⟩,⟨307,30,2,d306,d308,d30⟩] block624 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block672 : Covered 672 := advance
  [⟨449,198,1,d448,d450,d198⟩,⟨17,600,4,d16,d18,d600⟩,⟨79,570,1,d78,d80,d570⟩,⟨271,108,1,d270,d272,d108⟩,⟨79,570,2,d78,d80,d570⟩,⟨41,570,1,d40,d42,d570⟩,⟨461,192,1,d460,d462,d192⟩,⟨41,570,2,d40,d42,d570⟩,⟨307,348,1,d306,d308,d348⟩,⟨307,42,1,d306,d308,d42⟩,⟨307,348,2,d306,d308,d348⟩,⟨29,600,1,d28,d30,d600⟩,⟨89,570,1,d88,d90,d570⟩,⟨29,600,2,d28,d30,d600⟩,⟨199,462,1,d198,d200,d462⟩,⟨31,600,1,d30,d32,d600⟩,⟨3,660,1,d2,d4,d660⟩,⟨197,270,1,d196,d198,d270⟩,⟨5,660,1,d4,d6,d660⟩,⟨3,660,1,d2,d4,d660⟩,⟨7,660,1,d6,d8,d660⟩,⟨199,270,1,d198,d200,d270⟩,⟨7,660,2,d6,d8,d660⟩,⟨5,660,1,d4,d6,d660⟩] block648 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block696 : Covered 696 := advance
  [⟨521,150,1,d520,d522,d150⟩,⟨5,660,2,d4,d6,d660⟩,⟨521,150,2,d520,d522,d150⟩,⟨7,660,1,d6,d8,d660⟩,⟨199,462,4,d198,d200,d462⟩,⟨7,660,2,d6,d8,d660⟩,⟨17,660,1,d16,d18,d660⟩,⟨197,270,4,d196,d198,d270⟩,⟨19,660,1,d18,d20,d660⟩,⟨79,522,1,d78,d80,d522⟩,⟨19,660,2,d18,d20,d660⟩,⟨41,600,1,d40,d42,d600⟩,⟨17,660,3,d16,d18,d660⟩,⟨41,600,2,d40,d42,d600⟩,⟨19,660,3,d18,d20,d660⟩,⟨127,432,1,d126,d128,d432⟩,⟨0,0,0,[],[],[]⟩,⟨127,432,2,d126,d128,d432⟩,⟨29,660,1,d28,d30,d660⟩,⟨29,570,6,d28,d30,d570⟩,⟨31,660,1,d30,d32,d660⟩,⟨271,150,1,d270,d272,d150⟩,⟨31,660,2,d30,d32,d660⟩,⟨17,660,1,d16,d18,d660⟩] block672 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block720 : Covered 720 := advance
  [⟨29,660,3,d28,d30,d660⟩,⟨17,660,2,d16,d18,d660⟩,⟨127,570,1,d126,d128,d570⟩,⟨19,660,1,d18,d20,d660⟩,⟨127,570,2,d126,d128,d570⟩,⟨89,522,1,d88,d90,d522⟩,⟨41,660,1,d40,d42,d660⟩,⟨89,522,2,d88,d90,d522⟩,⟨271,432,1,d270,d272,d432⟩,⟨19,660,3,d18,d20,d660⟩,⟨701,4,1,d700,d702,d4⟩,⟨197,312,1,d196,d198,d312⟩,⟨701,6,1,d700,d702,d6⟩,⟨197,312,2,d196,d198,d312⟩,⟨701,6,2,d700,d702,d6⟩,⟨199,312,1,d198,d200,d312⟩,⟨701,4,3,d700,d702,d4⟩,⟨199,312,2,d198,d200,d312⟩,⟨521,192,1,d520,d522,d192⟩,⟨89,522,4,d88,d90,d522⟩,⟨521,192,2,d520,d522,d192⟩,⟨127,462,1,d126,d128,d462⟩,⟨271,432,4,d270,d272,d432⟩,⟨29,660,1,d28,d30,d660⟩] block696 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block744 : Covered 744 := advance
  [⟨197,522,1,d196,d198,d522⟩,⟨29,660,2,d28,d30,d660⟩,⟨199,522,1,d198,d200,d522⟩,⟨31,660,1,d30,d32,d660⟩,⟨199,522,2,d198,d200,d522⟩,⟨31,660,2,d30,d32,d660⟩,⟨197,522,3,d196,d198,d522⟩,⟨197,270,6,d196,d198,d270⟩,⟨127,600,1,d126,d128,d600⟩,⟨79,570,1,d78,d80,d570⟩,⟨127,600,2,d126,d128,d600⟩,⟨79,570,2,d78,d80,d570⟩,⟨461,270,1,d460,d462,d270⟩,⟨29,660,4,d28,d30,d660⟩,⟨271,462,1,d270,d272,d462⟩,⟨271,192,1,d270,d272,d192⟩,⟨271,462,2,d270,d272,d462⟩,⟨271,192,2,d270,d272,d192⟩,⟨461,270,3,d460,d462,d270⟩,⟨0,0,0,[],[],[]⟩,⟨79,660,1,d78,d80,d660⟩,⟨271,198,1,d270,d272,d198⟩,⟨79,660,2,d78,d80,d660⟩,⟨41,660,1,d40,d42,d660⟩] block720 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block768 : Covered 768 := advance
  [⟨701,42,1,d700,d702,d42⟩,⟨41,660,2,d40,d42,d660⟩,⟨727,18,1,d726,d728,d18⟩,⟨199,348,1,d198,d200,d348⟩,⟨727,18,2,d726,d728,d18⟩,⟨89,570,1,d88,d90,d570⟩,⟨89,660,1,d88,d90,d660⟩,⟨89,570,2,d88,d90,d570⟩,⟨89,660,2,d88,d90,d660⟩,⟨199,348,3,d198,d200,d348⟩,⟨79,660,4,d78,d80,d660⟩,⟨89,570,3,d88,d90,d570⟩,⟨89,660,3,d88,d90,d660⟩,⟨41,660,4,d40,d42,d660⟩,⟨727,30,1,d726,d728,d30⟩,⟨79,600,1,d78,d80,d600⟩,⟨727,30,2,d726,d728,d30⟩,⟨79,600,2,d78,d80,d600⟩,⟨449,312,1,d448,d450,d312⟩,⟨379,4,1,d378,d380,d4⟩,⟨449,312,2,d448,d450,d312⟩,⟨307,150,1,d306,d308,d150⟩,⟨271,432,6,d270,d272,d432⟩,⟨307,150,2,d306,d308,d150⟩] block744 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block792 : Covered 792 := advance
  [⟨197,570,1,d196,d198,d570⟩,⟨379,4,3,d378,d380,d4⟩,⟨199,570,1,d198,d200,d570⟩,⟨271,228,1,d270,d272,d228⟩,⟨199,570,2,d198,d200,d570⟩,⟨271,228,2,d270,d272,d228⟩,⟨461,312,1,d460,d462,d312⟩,⟨29,462,8,d28,d30,d462⟩,⟨463,312,1,d462,d464,d312⟩,⟨127,522,1,d126,d128,d522⟩,⟨463,312,2,d462,d464,d312⟩,⟨89,600,1,d88,d90,d600⟩,⟨461,312,3,d460,d462,d312⟩,⟨89,600,2,d88,d90,d600⟩,⟨463,312,3,d462,d464,d312⟩,⟨271,240,1,d270,d272,d240⟩,⟨199,570,4,d198,d200,d570⟩,⟨271,240,2,d270,d272,d240⟩,⟨89,570,7,d88,d90,d570⟩,⟨5,522,8,d4,d6,d522⟩,⟨127,660,1,d126,d128,d660⟩,⟨379,30,1,d378,d380,d30⟩,⟨127,660,2,d126,d128,d660⟩,⟨379,30,2,d378,d380,d30⟩] block768 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block816 : Covered 816 := advance
  [⟨521,270,1,d520,d522,d270⟩,⟨89,600,4,d88,d90,d600⟩,⟨271,522,1,d270,d272,d522⟩,⟨307,180,1,d306,d308,d180⟩,⟨271,522,2,d270,d272,d522⟩,⟨307,180,2,d306,d308,d180⟩,⟨197,600,1,d196,d198,d600⟩,⟨41,462,8,d40,d42,d462⟩,⟨199,600,1,d198,d200,d600⟩,⟨379,42,1,d378,d380,d42⟩,⟨199,600,2,d198,d200,d600⟩,⟨379,42,2,d378,d380,d42⟩,⟨197,600,3,d196,d198,d600⟩,⟨41,660,6,d40,d42,d660⟩,⟨199,600,3,d198,d200,d600⟩,⟨307,192,1,d306,d308,d192⟩,⟨271,522,4,d270,d272,d522⟩,⟨307,192,2,d306,d308,d192⟩,⟨461,348,1,d460,d462,d348⟩,⟨89,570,6,d88,d90,d570⟩,⟨379,432,1,d378,d380,d432⟩,⟨271,270,1,d270,d272,d270⟩,⟨3,810,1,d2,d4,d810⟩,⟨197,420,1,d196,d198,d420⟩] block792 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block840 : Covered 840 := advance
  [⟨5,810,1,d4,d6,d810⟩,⟨3,810,1,d2,d4,d810⟩,⟨7,810,1,d6,d8,d810⟩,⟨79,660,1,d78,d80,d660⟩,⟨7,810,2,d6,d8,d810⟩,⟨5,810,1,d4,d6,d810⟩,⟨5,810,3,d4,d6,d810⟩,⟨5,810,2,d4,d6,d810⟩,⟨811,12,1,d810,d812,d12⟩,⟨7,810,1,d6,d8,d810⟩,⟨811,12,2,d810,d812,d12⟩,⟨197,432,1,d196,d198,d432⟩,⟨17,810,1,d16,d18,d810⟩,⟨197,432,2,d196,d198,d432⟩,⟨19,810,1,d18,d20,d810⟩,⟨199,432,1,d198,d200,d432⟩,⟨3,828,1,d2,d4,d828⟩,⟨199,432,2,d198,d200,d432⟩,⟨5,828,1,d4,d6,d828⟩,⟨3,828,1,d2,d4,d828⟩,⟨7,828,1,d6,d8,d828⟩,⟨3,828,2,d2,d4,d828⟩,⟨7,828,2,d6,d8,d828⟩,⟨5,828,1,d4,d6,d828⟩] block816 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block864 : Covered 864 := advance
  [⟨29,810,1,d28,d30,d810⟩,⟨5,828,2,d4,d6,d828⟩,⟨31,810,1,d30,d32,d810⟩,⟨7,828,1,d6,d8,d828⟩,⟨31,810,2,d30,d32,d810⟩,⟨17,810,1,d16,d18,d810⟩,⟨17,828,1,d16,d18,d828⟩,⟨17,810,2,d16,d18,d810⟩,⟨19,828,1,d18,d20,d828⟩,⟨19,810,1,d18,d20,d810⟩,⟨19,828,2,d18,d20,d828⟩,⟨19,810,2,d18,d20,d810⟩,⟨41,810,1,d40,d42,d810⟩,⟨5,828,4,d4,d6,d828⟩,⟨811,42,1,d810,d812,d42⟩,⟨127,600,1,d126,d128,d600⟩,⟨811,42,2,d810,d812,d42⟩,⟨197,462,1,d196,d198,d462⟩,⟨29,828,1,d28,d30,d828⟩,⟨197,462,2,d196,d198,d462⟩,⟨31,828,1,d30,d32,d828⟩,⟨199,462,1,d198,d200,d462⟩,⟨3,858,1,d2,d4,d858⟩,⟨17,828,1,d16,d18,d828⟩] block840 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block888 : Covered 888 := advance
  [⟨5,858,1,d4,d6,d858⟩,⟨3,858,1,d2,d4,d858⟩,⟨7,858,1,d6,d8,d858⟩,⟨19,828,1,d18,d20,d828⟩,⟨7,858,2,d6,d8,d858⟩,⟨5,858,1,d4,d6,d858⟩,⟨41,828,1,d40,d42,d828⟩,⟨5,858,2,d4,d6,d858⟩,⟨271,600,1,d270,d272,d600⟩,⟨7,858,1,d6,d8,d858⟩,⟨271,600,2,d270,d272,d600⟩,⟨7,858,2,d6,d8,d858⟩,⟨17,858,1,d16,d18,d858⟩,⟨17,828,4,d16,d18,d828⟩,⟨19,858,1,d18,d20,d858⟩,⟨7,858,3,d6,d8,d858⟩,⟨19,858,2,d18,d20,d858⟩,⟨19,828,4,d18,d20,d828⟩,⟨449,432,1,d448,d450,d432⟩,⟨5,858,4,d4,d6,d858⟩,⟨463,420,1,d462,d464,d420⟩,⟨307,270,1,d306,d308,d270⟩,⟨3,882,1,d2,d4,d882⟩,⟨29,828,1,d28,d30,d828⟩] block864 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block912 : Covered 912 := advance
  [⟨5,882,1,d4,d6,d882⟩,⟨3,882,1,d2,d4,d882⟩,⟨7,882,1,d6,d8,d882⟩,⟨31,828,1,d30,d32,d828⟩,⟨7,882,2,d6,d8,d882⟩,⟨5,882,1,d4,d6,d882⟩,⟨461,432,1,d460,d462,d432⟩,⟨5,882,2,d4,d6,d882⟩,⟨463,432,1,d462,d464,d432⟩,⟨7,882,1,d6,d8,d882⟩,⟨463,432,2,d462,d464,d432⟩,⟨7,882,2,d6,d8,d882⟩,⟨17,882,1,d16,d18,d882⟩,⟨29,828,4,d28,d30,d828⟩,⟨19,882,1,d18,d20,d882⟩,⟨449,4,1,d448,d450,d4⟩,⟨19,882,2,d18,d20,d882⟩,⟨449,6,1,d448,d450,d6⟩,⟨17,882,3,d16,d18,d882⟩,⟨449,6,2,d448,d450,d6⟩,⟨79,828,1,d78,d80,d828⟩,⟨379,150,1,d378,d380,d150⟩,⟨79,828,2,d78,d80,d828⟩,⟨41,828,1,d40,d42,d828⟩] block888 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block936 : Covered 936 := advance
  [⟨29,882,1,d28,d30,d882⟩,⟨41,828,2,d40,d42,d828⟩,⟨31,882,1,d30,d32,d882⟩,⟨127,660,1,d126,d128,d660⟩,⟨31,882,2,d30,d32,d882⟩,⟨17,882,1,d16,d18,d882⟩,⟨89,828,1,d88,d90,d828⟩,⟨17,882,2,d16,d18,d882⟩,⟨727,192,1,d726,d728,d192⟩,⟨19,882,1,d18,d20,d882⟩,⟨727,192,2,d726,d728,d192⟩,⟨19,882,2,d18,d20,d882⟩,⟨41,882,1,d40,d42,d882⟩,⟨41,828,4,d40,d42,d828⟩,⟨463,462,1,d462,d464,d462⟩,⟨307,312,1,d306,d308,d312⟩,⟨463,462,2,d462,d464,d462⟩,⟨449,30,1,d448,d450,d30⟩,⟨701,228,1,d700,d702,d228⟩,⟨463,4,1,d462,d464,d4⟩,⟨271,660,1,d270,d272,d660⟩,⟨463,6,1,d462,d464,d6⟩,⟨929,4,1,d928,d930,d4⟩,⟨461,12,1,d460,d462,d12⟩] block912 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block960 : Covered 960 := advance
  [⟨929,6,1,d928,d930,d6⟩,⟨461,12,2,d460,d462,d12⟩,⟨79,858,1,d78,d80,d858⟩,⟨379,180,1,d378,d380,d180⟩,⟨79,858,2,d78,d80,d858⟩,⟨29,882,1,d28,d30,d882⟩,⟨521,420,1,d520,d522,d420⟩,⟨29,882,2,d28,d30,d882⟩,⟨521,420,2,d520,d522,d420⟩,⟨31,882,1,d30,d32,d882⟩,⟨271,660,4,d270,d272,d660⟩,⟨31,882,2,d30,d32,d882⟩,⟨89,858,1,d88,d90,d858⟩,⟨461,12,4,d460,d462,d12⟩,⟨379,570,1,d378,d380,d570⟩,⟨379,192,1,d378,d380,d192⟩,⟨379,570,2,d378,d380,d570⟩,⟨461,30,1,d460,d462,d30⟩,⟨521,432,1,d520,d522,d432⟩,⟨461,30,2,d460,d462,d30⟩,⟨127,828,1,d126,d128,d828⟩,⟨379,198,1,d378,d380,d198⟩,⟨127,828,2,d126,d128,d828⟩,⟨449,60,1,d448,d450,d60⟩] block936 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block984 : Covered 984 := advance
  [⟨929,30,1,d928,d930,d30⟩,⟨449,60,2,d448,d450,d60⟩,⟨79,882,1,d78,d80,d882⟩,⟨271,420,1,d270,d272,d420⟩,⟨79,882,2,d78,d80,d882⟩,⟨41,882,1,d40,d42,d882⟩,⟨929,30,3,d928,d930,d30⟩,⟨41,882,2,d40,d42,d882⟩,⟨307,660,1,d306,d308,d660⟩,⟨79,810,1,d78,d80,d810⟩,⟨307,660,2,d306,d308,d660⟩,⟨449,72,1,d448,d450,d72⟩,⟨89,882,1,d88,d90,d882⟩,⟨449,72,2,d448,d450,d72⟩,⟨967,6,1,d966,d968,d6⟩,⟨271,432,1,d270,d272,d432⟩,⟨967,6,2,d966,d968,d6⟩,⟨271,432,2,d270,d272,d432⟩,⟨89,882,3,d88,d90,d882⟩,⟨41,882,4,d40,d42,d882⟩,⟨379,600,1,d378,d380,d600⟩,⟨271,432,3,d270,d272,d432⟩,⟨379,600,2,d378,d380,d600⟩,⟨461,60,1,d460,d462,d60⟩] block960 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1008 : Covered 1008 := advance
  [⟨461,522,1,d460,d462,d522⟩,⟨461,60,2,d460,d462,d60⟩,⟨127,858,1,d126,d128,d858⟩,⟨79,828,1,d78,d80,d828⟩,⟨127,858,2,d126,d128,d858⟩,⟨89,810,1,d88,d90,d810⟩,⟨881,108,1,d880,d882,d108⟩,⟨89,810,2,d88,d90,d810⟩,⟨811,180,1,d810,d812,d180⟩,⟨79,828,3,d78,d80,d828⟩,⟨811,180,2,d810,d812,d180⟩,⟨197,600,1,d196,d198,d600⟩,⟨991,4,1,d990,d992,d4⟩,⟨197,600,2,d196,d198,d600⟩,⟨727,270,1,d726,d728,d270⟩,⟨199,600,1,d198,d200,d600⟩,⟨727,270,2,d726,d728,d270⟩,⟨199,600,2,d198,d200,d600⟩,⟨929,72,1,d928,d930,d72⟩,⟨89,810,4,d88,d90,d810⟩,⟨811,192,1,d810,d812,d192⟩,⟨271,462,1,d270,d272,d462⟩,⟨811,192,2,d810,d812,d192⟩,⟨89,828,1,d88,d90,d828⟩] block984 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1032 : Covered 1032 := advance
  [⟨197,810,1,d196,d198,d810⟩,⟨89,828,2,d88,d90,d828⟩,⟨127,882,1,d126,d128,d882⟩,⟨271,462,3,d270,d272,d462⟩,⟨127,882,2,d126,d128,d882⟩,⟨89,828,3,d88,d90,d828⟩,⟨701,312,1,d700,d702,d312⟩,⟨461,30,6,d460,d462,d30⟩,⟨701,312,2,d700,d702,d312⟩,⟨79,858,1,d78,d80,d858⟩,⟨811,192,4,d810,d812,d192⟩,⟨79,858,2,d78,d80,d858⟩,⟨449,570,1,d448,d450,d570⟩,⟨89,828,4,d88,d90,d828⟩,⟨991,30,1,d990,d992,d30⟩,⟨79,858,3,d78,d80,d858⟩,⟨3,1020,1,d2,d4,d1020⟩,⟨197,600,5,d196,d198,d600⟩,⟨5,1020,1,d4,d6,d1020⟩,⟨3,1020,1,d2,d4,d1020⟩,⟨7,1020,1,d6,d8,d1020⟩,⟨379,270,1,d378,d380,d270⟩,⟨7,1020,2,d6,d8,d1020⟩,⟨5,1020,1,d4,d6,d1020⟩] block1008 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1056 : Covered 1056 := advance
  [⟨461,570,1,d460,d462,d570⟩,⟨5,1020,2,d4,d6,d1020⟩,⟨463,570,1,d462,d464,d570⟩,⟨7,1020,1,d6,d8,d1020⟩,⟨3,1032,1,d2,d4,d1032⟩,⟨89,858,1,d88,d90,d858⟩,⟨5,1032,1,d4,d6,d1032⟩,⟨3,1032,1,d2,d4,d1032⟩,⟨7,1032,1,d6,d8,d1032⟩,⟨79,882,1,d78,d80,d882⟩,⟨7,1032,2,d6,d8,d1032⟩,⟨5,1032,1,d4,d6,d1032⟩,⟨521,522,1,d520,d522,d522⟩,⟨5,1032,2,d4,d6,d1032⟩,⟨521,522,2,d520,d522,d522⟩,⟨7,1032,1,d6,d8,d1032⟩,⟨463,570,4,d462,d464,d570⟩,⟨449,150,1,d448,d450,d150⟩,⟨17,1032,1,d16,d18,d1032⟩,⟨449,150,2,d448,d450,d150⟩,⟨19,1032,1,d18,d20,d1032⟩,⟨7,1032,3,d6,d8,d1032⟩,⟨3,1050,1,d2,d4,d1050⟩,⟨17,1020,1,d16,d18,d1020⟩] block1032 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1080 : Covered 1080 := advance
  [⟨5,1050,1,d4,d6,d1050⟩,⟨3,1050,1,d2,d4,d1050⟩,⟨7,1050,1,d6,d8,d1050⟩,⟨19,1020,1,d18,d20,d1020⟩,⟨7,1050,2,d6,d8,d1050⟩,⟨5,1050,1,d4,d6,d1050⟩,⟨29,1032,1,d28,d30,d1032⟩,⟨5,1050,2,d4,d6,d1050⟩,⟨31,1032,1,d30,d32,d1032⟩,⟨7,1050,1,d6,d8,d1050⟩,⟨31,1032,2,d30,d32,d1032⟩,⟨17,1032,1,d16,d18,d1032⟩,⟨17,1050,1,d16,d18,d1050⟩,⟨17,1032,2,d16,d18,d1032⟩,⟨19,1050,1,d18,d20,d1050⟩,⟨19,1032,1,d18,d20,d1032⟩,⟨19,1050,2,d18,d20,d1050⟩,⟨461,150,1,d460,d462,d150⟩,⟨41,1032,1,d40,d42,d1032⟩,⟨461,150,2,d460,d462,d150⟩,⟨727,348,1,d726,d728,d348⟩,⟨307,462,1,d306,d308,d462⟩,⟨727,348,2,d726,d728,d348⟩,⟨29,1020,1,d28,d30,d1020⟩] block1056 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1104 : Covered 1104 := advance
  [⟨29,1050,1,d28,d30,d1050⟩,⟨29,1020,2,d28,d30,d1020⟩,⟨31,1050,1,d30,d32,d1050⟩,⟨31,1020,1,d30,d32,d1020⟩,⟨31,1050,2,d30,d32,d1050⟩,⟨17,1050,1,d16,d18,d1050⟩,⟨29,1050,3,d28,d30,d1050⟩,⟨17,1050,2,d16,d18,d1050⟩,⟨859,228,1,d858,d860,d228⟩,⟨19,1050,1,d18,d20,d1050⟩,⟨859,228,2,d858,d860,d228⟩,⟨29,1032,1,d28,d30,d1032⟩,⟨41,1050,1,d40,d42,d1050⟩,⟨29,1032,2,d28,d30,d1032⟩,⟨41,1050,2,d40,d42,d1050⟩,⟨31,1032,1,d30,d32,d1032⟩,⟨3,1092,1,d2,d4,d1092⟩,⟨449,198,1,d448,d450,d198⟩,⟨5,1092,1,d4,d6,d1092⟩,⟨3,1092,1,d2,d4,d1092⟩,⟨7,1092,1,d6,d8,d1092⟩,⟨3,1092,2,d2,d4,d1092⟩,⟨7,1092,2,d6,d8,d1092⟩,⟨5,1092,1,d4,d6,d1092⟩] block1080 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1128 : Covered 1128 := advance
  [⟨5,1092,3,d4,d6,d1092⟩,⟨5,1092,2,d4,d6,d1092⟩,⟨7,1092,3,d6,d8,d1092⟩,⟨7,1092,1,d6,d8,d1092⟩,⟨811,42,8,d810,d812,d42⟩,⟨29,1050,1,d28,d30,d1050⟩,⟨17,1092,1,d16,d18,d1092⟩,⟨29,1050,2,d28,d30,d1050⟩,⟨19,1092,1,d18,d20,d1092⟩,⟨31,1050,1,d30,d32,d1050⟩,⟨19,1092,2,d18,d20,d1092⟩,⟨41,1032,1,d40,d42,d1032⟩,⟨17,1092,3,d16,d18,d1092⟩,⟨41,1032,2,d40,d42,d1032⟩,⟨307,810,1,d306,d308,d810⟩,⟨463,192,1,d462,d464,d192⟩,⟨307,810,2,d306,d308,d810⟩,⟨461,198,1,d460,d462,d198⟩,⟨29,1092,1,d28,d30,d1092⟩,⟨461,198,2,d460,d462,d198⟩,⟨31,1092,1,d30,d32,d1092⟩,⟨463,198,1,d462,d464,d198⟩,⟨31,1092,2,d30,d32,d1092⟩,⟨17,1092,1,d16,d18,d1092⟩] block1104 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1152 : Covered 1152 := advance
  [⟨929,198,1,d928,d930,d198⟩,⟨17,1092,2,d16,d18,d1092⟩,⟨79,1050,1,d78,d80,d1050⟩,⟨19,1092,1,d18,d20,d1092⟩,⟨79,1050,2,d78,d80,d1050⟩,⟨41,1050,1,d40,d42,d1050⟩,⟨41,1092,1,d40,d42,d1092⟩,⟨41,1050,2,d40,d42,d1050⟩,⟨307,828,1,d306,d308,d828⟩,⟨127,882,1,d126,d128,d882⟩,⟨307,828,2,d306,d308,d828⟩,⟨449,240,1,d448,d450,d240⟩,⟨89,1050,1,d88,d90,d1050⟩,⟨449,240,2,d448,d450,d240⟩,⟨991,150,1,d990,d992,d150⟩,⟨271,600,1,d270,d272,d600⟩,⟨991,150,2,d990,d992,d150⟩,⟨271,600,2,d270,d272,d600⟩,⟨89,1050,3,d88,d90,d1050⟩,⟨41,1050,4,d40,d42,d1050⟩,⟨127,1020,1,d126,d128,d1020⟩,⟨271,600,3,d270,d272,d600⟩,⟨127,1020,2,d126,d128,d1020⟩,⟨29,1092,1,d28,d30,d1092⟩] block1128 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1176 : Covered 1176 := advance
  [⟨881,270,1,d880,d882,d270⟩,⟨29,1092,2,d28,d30,d1092⟩,⟨271,882,1,d270,d272,d882⟩,⟨31,1092,1,d30,d32,d1092⟩,⟨3,1152,1,d2,d4,d1152⟩,⟨31,1092,2,d30,d32,d1092⟩,⟨5,1152,1,d4,d6,d1152⟩,⟨3,1152,1,d2,d4,d1152⟩,⟨7,1152,1,d6,d8,d1152⟩,⟨3,1152,2,d2,d4,d1152⟩,⟨7,1152,2,d6,d8,d1152⟩,⟨5,1152,1,d4,d6,d1152⟩,⟨701,462,1,d700,d702,d462⟩,⟨5,1152,2,d4,d6,d1152⟩,⟨307,858,1,d306,d308,d858⟩,⟨7,1152,1,d6,d8,d1152⟩,⟨307,858,2,d306,d308,d858⟩,⟨449,270,1,d448,d450,d270⟩,⟨17,1152,1,d16,d18,d1152⟩,⟨449,270,2,d448,d450,d270⟩,⟨19,1152,1,d18,d20,d1152⟩,⟨7,1152,3,d6,d8,d1152⟩,⟨19,1152,2,d18,d20,d1152⟩,⟨41,1092,1,d40,d42,d1092⟩] block1152 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1200 : Covered 1200 := advance
  [⟨17,1152,3,d16,d18,d1152⟩,⟨41,1092,2,d40,d42,d1092⟩,⟨127,1050,1,d126,d128,d1050⟩,⟨79,1020,1,d78,d80,d1020⟩,⟨127,1050,2,d126,d128,d1050⟩,⟨79,1020,2,d78,d80,d1020⟩,⟨29,1152,1,d28,d30,d1152⟩,⟨449,270,4,d448,d450,d270⟩,⟨31,1152,1,d30,d32,d1152⟩,⟨307,570,1,d306,d308,d570⟩,⟨31,1152,2,d30,d32,d1152⟩,⟨17,1152,1,d16,d18,d1152⟩,⟨29,1152,3,d28,d30,d1152⟩,⟨17,1152,2,d16,d18,d1152⟩,⟨307,882,1,d306,d308,d882⟩,⟨19,1152,1,d18,d20,d1152⟩,⟨307,882,2,d306,d308,d882⟩,⟨461,270,1,d460,d462,d270⟩,⟨41,1152,1,d40,d42,d1152⟩,⟨461,270,2,d460,d462,d270⟩,⟨967,228,1,d966,d968,d228⟩,⟨463,270,1,d462,d464,d270⟩,⟨967,228,2,d966,d968,d228⟩,⟨89,1020,1,d88,d90,d1020⟩] block1176 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1224 : Covered 1224 := advance
  [⟨929,270,1,d928,d930,d270⟩,⟨89,1020,2,d88,d90,d1020⟩,⟨929,270,2,d928,d930,d270⟩,⟨271,660,1,d270,d272,d660⟩,⟨307,882,4,d306,d308,d882⟩,⟨197,810,1,d196,d198,d810⟩,⟨929,270,3,d928,d930,d270⟩,⟨197,810,2,d196,d198,d810⟩,⟨379,828,1,d378,d380,d828⟩,⟨79,1050,1,d78,d80,d1050⟩,⟨379,828,2,d378,d380,d828⟩,⟨29,1152,1,d28,d30,d1152⟩,⟨29,1152,5,d28,d30,d1152⟩,⟨29,1152,2,d28,d30,d1152⟩,⟨379,828,3,d378,d380,d828⟩,⟨31,1152,1,d30,d32,d1152⟩,⟨271,882,6,d270,d272,d882⟩,⟨31,1152,2,d30,d32,d1152⟩,⟨197,1020,1,d196,d198,d1020⟩,⟨197,810,4,d196,d198,d810⟩,⟨127,1092,1,d126,d128,d1092⟩,⟨379,462,1,d378,d380,d462⟩,⟨1217,4,1,d1216,d1218,d4⟩,⟨197,828,1,d196,d198,d828⟩] block1200 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1248 : Covered 1248 := advance
  [⟨701,522,1,d700,d702,d522⟩,⟨197,828,2,d196,d198,d828⟩,⟨701,522,2,d700,d702,d522⟩,⟨199,828,1,d198,d200,d828⟩,⟨1217,4,3,d1216,d1218,d4⟩,⟨89,1050,1,d88,d90,d1050⟩,⟨197,1032,1,d196,d198,d1032⟩,⟨89,1050,2,d88,d90,d1050⟩,⟨79,1152,1,d78,d80,d1152⟩,⟨199,828,3,d198,d200,d828⟩,⟨3,1230,1,d2,d4,d1230⟩,⟨41,1152,1,d40,d42,d1152⟩,⟨5,1230,1,d4,d6,d1230⟩,⟨3,1230,1,d2,d4,d1230⟩,⟨7,1230,1,d6,d8,d1230⟩,⟨463,312,1,d462,d464,d312⟩,⟨7,1230,2,d6,d8,d1230⟩,⟨5,1230,1,d4,d6,d1230⟩,⟨89,1152,1,d88,d90,d1152⟩,⟨5,1230,2,d4,d6,d1230⟩,⟨811,432,1,d810,d812,d432⟩,⟨7,1230,1,d6,d8,d1230⟩,⟨811,432,2,d810,d812,d432⟩,⟨449,348,1,d448,d450,d348⟩] block1224 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1272 : Covered 1272 := advance
  [⟨17,1230,1,d16,d18,d1230⟩,⟨449,348,2,d448,d450,d348⟩,⟨19,1230,1,d18,d20,d1230⟩,⟨79,1092,1,d78,d80,d1092⟩,⟨19,1230,2,d18,d20,d1230⟩,⟨197,858,1,d196,d198,d858⟩,⟨17,1230,3,d16,d18,d1230⟩,⟨197,858,2,d196,d198,d858⟩,⟨19,1230,3,d18,d20,d1230⟩,⟨199,858,1,d198,d200,d858⟩,⟨811,432,4,d810,d812,d432⟩,⟨199,858,2,d198,d200,d858⟩,⟨29,1230,1,d28,d30,d1230⟩,⟨449,348,4,d448,d450,d348⟩,⟨31,1230,1,d30,d32,d1230⟩,⟨199,858,3,d198,d200,d858⟩,⟨31,1230,2,d30,d32,d1230⟩,⟨17,1230,1,d16,d18,d1230⟩,⟨29,1230,3,d28,d30,d1230⟩,⟨17,1230,2,d16,d18,d1230⟩,⟨919,348,1,d918,d920,d348⟩,⟨19,1230,1,d18,d20,d1230⟩,⟨919,348,2,d918,d920,d348⟩,⟨89,1092,1,d88,d90,d1092⟩] block1248 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1296 : Covered 1296 := advance
  [⟨41,1230,1,d40,d42,d1230⟩,⟨89,1092,2,d88,d90,d1092⟩,⟨463,810,1,d462,d464,d810⟩,⟨127,1020,1,d126,d128,d1020⟩,⟨463,810,2,d462,d464,d810⟩,⟨197,882,1,d196,d198,d882⟩,⟨449,828,1,d448,d450,d828⟩,⟨197,882,2,d196,d198,d882⟩,⟨127,1152,1,d126,d128,d1152⟩,⟨199,882,1,d198,d200,d882⟩,⟨127,1152,2,d126,d128,d1152⟩,⟨521,240,1,d520,d522,d240⟩,⟨449,828,3,d448,d450,d828⟩,⟨521,240,2,d520,d522,d240⟩,⟨127,1152,3,d126,d128,d1152⟩,⟨127,1032,1,d126,d128,d1032⟩,⟨463,810,4,d462,d464,d810⟩,⟨29,1230,1,d28,d30,d1230⟩,⟨197,1092,1,d196,d198,d1092⟩,⟨29,1230,2,d28,d30,d1230⟩,⟨199,1092,1,d198,d200,d1092⟩,⟨31,1230,1,d30,d32,d1230⟩,⟨3,1290,1,d2,d4,d1290⟩,⟨31,1230,2,d30,d32,d1230⟩] block1272 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1320 : Covered 1320 := advance
  [⟨5,1290,1,d4,d6,d1290⟩,⟨3,1290,1,d2,d4,d1290⟩,⟨7,1290,1,d6,d8,d1290⟩,⟨3,1290,2,d2,d4,d1290⟩,⟨7,1290,2,d6,d8,d1290⟩,⟨5,1290,1,d4,d6,d1290⟩,⟨701,600,1,d700,d702,d600⟩,⟨5,1290,2,d4,d6,d1290⟩,⟨271,1032,1,d270,d272,d1032⟩,⟨7,1290,1,d6,d8,d1290⟩,⟨3,1302,1,d2,d4,d1302⟩,⟨7,1290,2,d6,d8,d1290⟩,⟨5,1302,1,d4,d6,d1302⟩,⟨3,1302,1,d2,d4,d1302⟩,⟨7,1302,1,d6,d8,d1302⟩,⟨79,1152,1,d78,d80,d1152⟩,⟨7,1302,2,d6,d8,d1302⟩,⟨5,1302,1,d4,d6,d1302⟩,⟨881,432,1,d880,d882,d432⟩,⟨5,1302,2,d4,d6,d1302⟩,⟨967,348,1,d966,d968,d348⟩,⟨7,1302,1,d6,d8,d1302⟩,⟨967,348,2,d966,d968,d348⟩,⟨449,420,1,d448,d450,d420⟩] block1296 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1344 : Covered 1344 := advance
  [⟨17,1302,1,d16,d18,d1302⟩,⟨449,420,2,d448,d450,d420⟩,⟨19,1302,1,d18,d20,d1302⟩,⟨7,1302,3,d6,d8,d1302⟩,⟨3,1320,1,d2,d4,d1320⟩,⟨17,1290,1,d16,d18,d1290⟩,⟨5,1320,1,d4,d6,d1320⟩,⟨3,1320,1,d2,d4,d1320⟩,⟨7,1320,1,d6,d8,d1320⟩,⟨19,1290,1,d18,d20,d1290⟩,⟨7,1320,2,d6,d8,d1320⟩,⟨5,1320,1,d4,d6,d1320⟩,⟨29,1302,1,d28,d30,d1302⟩,⟨5,1320,2,d4,d6,d1320⟩,⟨31,1302,1,d30,d32,d1302⟩,⟨7,1320,1,d6,d8,d1320⟩,⟨31,1302,2,d30,d32,d1302⟩,⟨17,1302,1,d16,d18,d1302⟩,⟨17,1320,1,d16,d18,d1320⟩,⟨17,1302,2,d16,d18,d1302⟩,⟨19,1320,1,d18,d20,d1320⟩,⟨19,1302,1,d18,d20,d1302⟩,⟨19,1320,2,d18,d20,d1320⟩,⟨461,420,1,d460,d462,d420⟩] block1320 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1368 : Covered 1368 := advance
  [⟨41,1302,1,d40,d42,d1302⟩,⟨461,420,2,d460,d462,d420⟩,⟨463,882,1,d462,d464,d882⟩,⟨127,1092,1,d126,d128,d1092⟩,⟨463,882,2,d462,d464,d882⟩,⟨29,1290,1,d28,d30,d1290⟩,⟨29,1320,1,d28,d30,d1320⟩,⟨29,1290,2,d28,d30,d1290⟩,⟨31,1320,1,d30,d32,d1320⟩,⟨31,1290,1,d30,d32,d1290⟩,⟨31,1320,2,d30,d32,d1320⟩,⟨17,1320,1,d16,d18,d1320⟩,⟨29,1320,3,d28,d30,d1320⟩,⟨17,1320,2,d16,d18,d1320⟩,⟨127,1230,1,d126,d128,d1230⟩,⟨19,1320,1,d18,d20,d1320⟩,⟨127,1230,2,d126,d128,d1230⟩,⟨29,1302,1,d28,d30,d1302⟩,⟨41,1320,1,d40,d42,d1320⟩,⟨29,1302,2,d28,d30,d1302⟩,⟨271,1092,1,d270,d272,d1092⟩,⟨31,1302,1,d30,d32,d1302⟩,⟨271,1092,2,d270,d272,d1092⟩,⟨31,1302,2,d30,d32,d1302⟩] block1344 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1392 : Covered 1392 := advance
  [⟨1217,150,1,d1216,d1218,d150⟩,⟨17,1320,4,d16,d18,d1320⟩,⟨79,1290,1,d78,d80,d1290⟩,⟨271,828,1,d270,d272,d828⟩,⟨79,1290,2,d78,d80,d1290⟩,⟨41,1290,1,d40,d42,d1290⟩,⟨1301,72,1,d1300,d1302,d72⟩,⟨41,1290,2,d40,d42,d1290⟩,⟨1301,72,2,d1300,d1302,d72⟩,⟨271,828,3,d270,d272,d828⟩,⟨271,1092,4,d270,d272,d1092⟩,⟨29,1320,1,d28,d30,d1320⟩,⟨89,1290,1,d88,d90,d1290⟩,⟨29,1320,2,d28,d30,d1320⟩,⟨79,1302,1,d78,d80,d1302⟩,⟨31,1320,1,d30,d32,d1320⟩,⟨79,1302,2,d78,d80,d1302⟩,⟨41,1302,1,d40,d42,d1302⟩,⟨89,1290,3,d88,d90,d1290⟩,⟨41,1302,2,d40,d42,d1302⟩,⟨727,660,1,d726,d728,d660⟩,⟨79,1230,1,d78,d80,d1230⟩,⟨727,660,2,d726,d728,d660⟩,⟨521,348,1,d520,d522,d348⟩] block1368 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1416 : Covered 1416 := advance
  [⟨89,1302,1,d88,d90,d1302⟩,⟨521,348,2,d520,d522,d348⟩,⟨89,1302,2,d88,d90,d1302⟩,⟨79,1230,3,d78,d80,d1230⟩,⟨79,1302,4,d78,d80,d1302⟩,⟨521,348,3,d520,d522,d348⟩,⟨1217,180,1,d1216,d1218,d180⟩,⟨41,1302,4,d40,d42,d1302⟩,⟨79,1320,1,d78,d80,d1320⟩,⟨271,858,1,d270,d272,d858⟩,⟨79,1320,2,d78,d80,d1320⟩,⟨41,1320,1,d40,d42,d1320⟩,⟨521,882,1,d520,d522,d882⟩,⟨41,1320,2,d40,d42,d1320⟩,⟨521,882,2,d520,d522,d882⟩,⟨127,1152,1,d126,d128,d1152⟩,⟨463,882,6,d462,d464,d882⟩,⟨89,1230,1,d88,d90,d1230⟩,⟨89,1320,1,d88,d90,d1320⟩,⟨89,1230,2,d88,d90,d1230⟩,⟨379,1032,1,d378,d380,d1032⟩,⟨127,1152,3,d126,d128,d1152⟩,⟨1409,4,1,d1408,d1410,d4⟩,⟨197,1020,1,d196,d198,d1020⟩] block1392 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1440 : Covered 1440 := advance
  [⟨1217,198,1,d1216,d1218,d198⟩,⟨197,1020,2,d196,d198,d1020⟩,⟨127,1290,1,d126,d128,d1290⟩,⟨199,1020,1,d198,d200,d1020⟩,⟨127,1290,2,d126,d128,d1290⟩,⟨449,522,1,d448,d450,d522⟩,⟨1409,12,1,d1408,d1410,d12⟩,⟨449,522,2,d448,d450,d522⟩,⟨271,1152,1,d270,d272,d1152⟩,⟨271,882,1,d270,d272,d882⟩,⟨271,1152,2,d270,d272,d1152⟩,⟨197,1032,1,d196,d198,d1032⟩,⟨197,1230,1,d196,d198,d1230⟩,⟨197,1032,2,d196,d198,d1032⟩,⟨127,1302,1,d126,d128,d1302⟩,⟨199,1032,1,d198,d200,d1032⟩,⟨3,1428,1,d2,d4,d1428⟩,⟨701,30,1,d700,d702,d30⟩,⟨5,1428,1,d4,d6,d1428⟩,⟨3,1428,1,d2,d4,d1428⟩,⟨7,1428,1,d6,d8,d1428⟩,⟨3,1428,2,d2,d4,d1428⟩,⟨7,1428,2,d6,d8,d1428⟩,⟨5,1428,1,d4,d6,d1428⟩] block1416 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1464 : Covered 1464 := advance
  [⟨1289,150,1,d1288,d1290,d150⟩,⟨5,1428,2,d4,d6,d1428⟩,⟨919,522,1,d918,d920,d522⟩,⟨7,1428,1,d6,d8,d1428⟩,⟨919,522,2,d918,d920,d522⟩,⟨197,1050,1,d196,d198,d1050⟩,⟨17,1428,1,d16,d18,d1428⟩,⟨197,1050,2,d196,d198,d1050⟩,⟨19,1428,1,d18,d20,d1428⟩,⟨79,1290,1,d78,d80,d1290⟩,⟨19,1428,2,d18,d20,d1428⟩,⟨79,1290,2,d78,d80,d1290⟩,⟨881,570,1,d880,d882,d570⟩,⟨5,1428,4,d4,d6,d1428⟩,⟨991,462,1,d990,d992,d462⟩,⟨79,1290,3,d78,d80,d1290⟩,⟨3,1452,1,d2,d4,d1452⟩,⟨7,1428,4,d6,d8,d1428⟩,⟨5,1452,1,d4,d6,d1452⟩,⟨3,1452,1,d2,d4,d1452⟩,⟨7,1452,1,d6,d8,d1452⟩,⟨79,1302,1,d78,d80,d1302⟩,⟨7,1452,2,d6,d8,d1452⟩,⟨5,1452,1,d4,d6,d1452⟩] block1440 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1488 : Covered 1488 := advance
  [⟨5,1452,3,d4,d6,d1452⟩,⟨5,1452,2,d4,d6,d1452⟩,⟨7,1452,3,d6,d8,d1452⟩,⟨7,1452,1,d6,d8,d1452⟩,⟨991,462,4,d990,d992,d462⟩,⟨89,1290,1,d88,d90,d1290⟩,⟨17,1452,1,d16,d18,d1452⟩,⟨89,1290,2,d88,d90,d1290⟩,⟨19,1452,1,d18,d20,d1452⟩,⟨307,858,1,d306,d308,d858⟩,⟨19,1452,2,d18,d20,d1452⟩,⟨521,432,1,d520,d522,d432⟩,⟨1471,4,1,d1470,d1472,d4⟩,⟨521,432,2,d520,d522,d432⟩,⟨1471,6,1,d1470,d1472,d6⟩,⟨79,1320,1,d78,d80,d1320⟩,⟨1471,6,2,d1470,d1472,d6⟩,⟨89,1302,1,d88,d90,d1302⟩,⟨29,1452,1,d28,d30,d1452⟩,⟨89,1302,2,d88,d90,d1302⟩,⟨31,1452,1,d30,d32,d1452⟩,⟨127,1230,1,d126,d128,d1230⟩,⟨3,1482,1,d2,d4,d1482⟩,⟨17,1452,1,d16,d18,d1452⟩] block1464 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1512 : Covered 1512 := advance
  [⟨5,1482,1,d4,d6,d1482⟩,⟨3,1482,1,d2,d4,d1482⟩,⟨7,1482,1,d6,d8,d1482⟩,⟨19,1452,1,d18,d20,d1452⟩,⟨3,1488,1,d2,d4,d1488⟩,⟨5,1482,1,d4,d6,d1482⟩,⟨5,1488,1,d4,d6,d1488⟩,⟨3,1488,1,d2,d4,d1488⟩,⟨7,1488,1,d6,d8,d1488⟩,⟨7,1482,1,d6,d8,d1482⟩,⟨7,1488,2,d6,d8,d1488⟩,⟨5,1488,1,d4,d6,d1488⟩,⟨17,1482,1,d16,d18,d1482⟩,⟨5,1488,2,d4,d6,d1488⟩,⟨19,1482,1,d18,d20,d1482⟩,⟨7,1488,1,d6,d8,d1488⟩,⟨19,1482,2,d18,d20,d1482⟩,⟨521,462,1,d520,d522,d462⟩,⟨17,1488,1,d16,d18,d1488⟩,⟨521,462,2,d520,d522,d462⟩,⟨19,1488,1,d18,d20,d1488⟩,⟨7,1488,3,d6,d8,d1488⟩,⟨19,1488,2,d18,d20,d1488⟩,⟨29,1452,1,d28,d30,d1452⟩] block1488 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1536 : Covered 1536 := advance
  [⟨29,1482,1,d28,d30,d1482⟩,⟨29,1452,2,d28,d30,d1452⟩,⟨31,1482,1,d30,d32,d1482⟩,⟨31,1452,1,d30,d32,d1452⟩,⟨31,1482,2,d30,d32,d1482⟩,⟨17,1482,1,d16,d18,d1482⟩,⟨29,1488,1,d28,d30,d1488⟩,⟨17,1482,2,d16,d18,d1482⟩,⟨31,1488,1,d30,d32,d1488⟩,⟨19,1482,1,d18,d20,d1482⟩,⟨31,1488,2,d30,d32,d1488⟩,⟨17,1488,1,d16,d18,d1488⟩,⟨41,1482,1,d40,d42,d1482⟩,⟨17,1488,2,d16,d18,d1488⟩,⟨1483,42,1,d1482,d1484,d42⟩,⟨19,1488,1,d18,d20,d1488⟩,⟨1483,42,2,d1482,d1484,d42⟩,⟨19,1488,2,d18,d20,d1488⟩,⟨41,1488,1,d40,d42,d1488⟩,⟨17,1482,4,d16,d18,d1482⟩,⟨79,1452,1,d78,d80,d1452⟩,⟨19,1488,3,d18,d20,d1488⟩,⟨79,1452,2,d78,d80,d1452⟩,⟨41,1452,1,d40,d42,d1452⟩] block1512 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1560 : Covered 1560 := advance
  [⟨41,1488,3,d40,d42,d1488⟩,⟨41,1452,2,d40,d42,d1452⟩,⟨307,1230,1,d306,d308,d1230⟩,⟨379,270,9,d378,d380,d270⟩,⟨307,1230,2,d306,d308,d1230⟩,⟨29,1482,1,d28,d30,d1482⟩,⟨89,1452,1,d88,d90,d1452⟩,⟨29,1482,2,d28,d30,d1482⟩,⟨1231,312,1,d1230,d1232,d312⟩,⟨31,1482,1,d30,d32,d1482⟩,⟨1231,312,2,d1230,d1232,d312⟩,⟨29,1488,1,d28,d30,d1488⟩,⟨89,1452,3,d88,d90,d1452⟩,⟨29,1488,2,d28,d30,d1488⟩,⟨1231,312,3,d1230,d1232,d312⟩,⟨31,1488,1,d30,d32,d1488⟩,⟨307,1230,4,d306,d308,d1230⟩,⟨701,150,1,d700,d702,d150⟩,⟨461,1092,1,d460,d462,d1092⟩,⟨701,150,2,d700,d702,d150⟩,⟨127,1428,1,d126,d128,d1428⟩,⟨127,1302,1,d126,d128,d1302⟩,⟨127,1428,2,d126,d128,d1428⟩,⟨449,660,1,d448,d450,d660⟩] block1536 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1584 : Covered 1584 := advance
  [⟨701,858,1,d700,d702,d858⟩,⟨449,660,2,d448,d450,d660⟩,⟨79,1482,1,d78,d80,d1482⟩,⟨271,1020,1,d270,d272,d1020⟩,⟨79,1482,2,d78,d80,d1482⟩,⟨41,1482,1,d40,d42,d1482⟩,⟨1217,348,1,d1216,d1218,d348⟩,⟨41,1482,2,d40,d42,d1482⟩,⟨79,1488,1,d78,d80,d1488⟩,⟨379,810,1,d378,d380,d810⟩,⟨79,1488,2,d78,d80,d1488⟩,⟨41,1488,1,d40,d42,d1488⟩,⟨89,1482,1,d88,d90,d1482⟩,⟨41,1488,2,d40,d42,d1488⟩,⟨271,1302,1,d270,d272,d1302⟩,⟨127,1320,1,d126,d128,d1320⟩,⟨271,1302,2,d270,d272,d1302⟩,⟨127,1320,2,d126,d128,d1320⟩,⟨89,1488,1,d88,d90,d1488⟩,⟨41,1482,4,d40,d42,d1482⟩,⟨127,1452,1,d126,d128,d1452⟩,⟨127,1320,3,d126,d128,d1320⟩,⟨127,1452,2,d126,d128,d1452⟩,⟨461,660,1,d460,d462,d660⟩] block1560 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1608 : Covered 1608 := advance
  [⟨701,882,1,d700,d702,d882⟩,⟨461,660,2,d460,d462,d660⟩,⟨727,858,1,d726,d728,d858⟩,⟨79,1428,1,d78,d80,d1428⟩,⟨727,858,2,d726,d728,d858⟩,⟨79,1428,2,d78,d80,d1428⟩,⟨929,660,1,d928,d930,d660⟩,⟨17,1302,8,d16,d18,d1302⟩,⟨271,1320,1,d270,d272,d1320⟩,⟨271,1050,1,d270,d272,d1050⟩,⟨271,1320,2,d270,d272,d1320⟩,⟨701,192,1,d700,d702,d192⟩,⟨929,660,3,d928,d930,d660⟩,⟨701,192,2,d700,d702,d192⟩,⟨307,1290,1,d306,d308,d1290⟩,⟨271,1050,3,d270,d272,d1050⟩,⟨307,1290,2,d306,d308,d1290⟩,⟨701,198,1,d700,d702,d198⟩,⟨449,1152,1,d448,d450,d1152⟩,⟨701,198,2,d700,d702,d198⟩,⟨449,1152,2,d448,d450,d1152⟩,⟨727,150,1,d726,d728,d150⟩,⟨271,1320,4,d270,d272,d1320⟩,⟨89,1428,1,d88,d90,d1428⟩] block1584 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1632 : Covered 1632 := advance
  [⟨1409,198,1,d1408,d1410,d198⟩,⟨89,1428,2,d88,d90,d1428⟩,⟨127,1482,1,d126,d128,d1482⟩,⟨79,1452,1,d78,d80,d1452⟩,⟨127,1482,2,d126,d128,d1482⟩,⟨521,570,1,d520,d522,d570⟩,⟨461,1152,1,d460,d462,d1152⟩,⟨521,570,2,d520,d522,d570⟩,⟨127,1488,1,d126,d128,d1488⟩,⟨379,858,1,d378,d380,d858⟩,⟨127,1488,2,d126,d128,d1488⟩,⟨379,858,2,d378,d380,d858⟩,⟨461,1152,3,d460,d462,d1152⟩,⟨89,1428,4,d88,d90,d1428⟩,⟨811,810,1,d810,d812,d810⟩,⟨379,858,3,d378,d380,d858⟩,⟨3,1620,1,d2,d4,d1620⟩,⟨197,1230,1,d196,d198,d1230⟩,⟨5,1620,1,d4,d6,d1620⟩,⟨3,1620,1,d2,d4,d1620⟩,⟨7,1620,1,d6,d8,d1620⟩,⟨199,1230,1,d198,d200,d1230⟩,⟨7,1620,2,d6,d8,d1620⟩,⟨5,1620,1,d4,d6,d1620⟩] block1608 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1656 : Covered 1656 := advance
  [⟨1481,150,1,d1480,d1482,d150⟩,⟨5,1620,2,d4,d6,d1620⟩,⟨1483,150,1,d1482,d1484,d150⟩,⟨7,1620,1,d6,d8,d1620⟩,⟨1483,150,2,d1482,d1484,d150⟩,⟨7,1620,2,d6,d8,d1620⟩,⟨17,1620,1,d16,d18,d1620⟩,⟨197,1230,4,d196,d198,d1230⟩,⟨19,1620,1,d18,d20,d1620⟩,⟨79,1482,1,d78,d80,d1482⟩,⟨19,1620,2,d18,d20,d1620⟩,⟨521,600,1,d520,d522,d600⟩,⟨17,1620,3,d16,d18,d1620⟩,⟨521,600,2,d520,d522,d600⟩,⟨19,1620,3,d18,d20,d1620⟩,⟨79,1488,1,d78,d80,d1488⟩,⟨1483,150,4,d1482,d1484,d150⟩,⟨79,1488,2,d78,d80,d1488⟩,⟨29,1620,1,d28,d30,d1620⟩,⟨29,570,10,d28,d30,d570⟩,⟨31,1620,1,d30,d32,d1620⟩,⟨727,198,1,d726,d728,d198⟩,⟨31,1620,2,d30,d32,d1620⟩,⟨17,1620,1,d16,d18,d1620⟩] block1632 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1680 : Covered 1680 := advance
  [⟨29,1620,3,d28,d30,d1620⟩,⟨17,1620,2,d16,d18,d1620⟩,⟨31,1620,3,d30,d32,d1620⟩,⟨19,1620,1,d18,d20,d1620⟩,⟨307,1290,6,d306,d308,d1290⟩,⟨89,1482,1,d88,d90,d1482⟩,⟨41,1620,1,d40,d42,d1620⟩,⟨89,1482,2,d88,d90,d1482⟩,⟨1231,432,1,d1230,d1232,d432⟩,⟨307,1050,1,d306,d308,d1050⟩,⟨1231,432,2,d1230,d1232,d432⟩,⟨89,1488,1,d88,d90,d1488⟩,⟨41,1620,3,d40,d42,d1620⟩,⟨89,1488,2,d88,d90,d1488⟩,⟨379,1290,1,d378,d380,d1290⟩,⟨307,1050,3,d306,d308,d1050⟩,⟨379,1290,2,d378,d380,d1290⟩,⟨701,270,1,d700,d702,d270⟩,⟨521,1152,1,d520,d522,d1152⟩,⟨701,270,2,d700,d702,d270⟩,⟨1483,192,1,d1482,d1484,d192⟩,⟨79,1488,5,d78,d80,d1488⟩,⟨1483,192,2,d1482,d1484,d192⟩,⟨29,1620,1,d28,d30,d1620⟩] block1656 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1704 : Covered 1704 := advance
  [⟨197,1482,1,d196,d198,d1482⟩,⟨29,1620,2,d28,d30,d1620⟩,⟨199,1482,1,d198,d200,d1482⟩,⟨31,1620,1,d30,d32,d1620⟩,⟨199,1482,2,d198,d200,d1482⟩,⟨197,1290,1,d196,d198,d1290⟩,⟨197,1488,1,d196,d198,d1488⟩,⟨197,1290,2,d196,d198,d1290⟩,⟨199,1488,1,d198,d200,d1488⟩,⟨199,1290,1,d198,d200,d1290⟩,⟨199,1488,2,d198,d200,d1488⟩,⟨199,1290,2,d198,d200,d1290⟩,⟨461,1230,1,d460,d462,d1230⟩,⟨29,1620,4,d28,d30,d1620⟩,⟨463,1230,1,d462,d464,d1230⟩,⟨271,1152,1,d270,d272,d1152⟩,⟨463,1230,2,d462,d464,d1230⟩,⟨197,1302,1,d196,d198,d1302⟩,⟨461,1230,3,d460,d462,d1230⟩,⟨197,1302,2,d196,d198,d1302⟩,⟨79,1620,1,d78,d80,d1620⟩,⟨199,1302,1,d198,d200,d1302⟩,⟨79,1620,2,d78,d80,d1620⟩,⟨41,1620,1,d40,d42,d1620⟩] block1680 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1728 : Covered 1728 := advance
  [⟨521,1152,5,d520,d522,d1152⟩,⟨41,1620,2,d40,d42,d1620⟩,⟨79,1620,3,d78,d80,d1620⟩,⟨127,1452,1,d126,d128,d1452⟩,⟨463,1230,4,d462,d464,d1230⟩,⟨449,810,1,d448,d450,d810⟩,⟨89,1620,1,d88,d90,d1620⟩,⟨449,810,2,d448,d450,d810⟩,⟨1471,240,1,d1470,d1472,d240⟩,⟨127,1452,3,d126,d128,d1452⟩,⟨1471,240,2,d1470,d1472,d240⟩,⟨197,1320,1,d196,d198,d1320⟩,⟨89,1620,3,d88,d90,d1620⟩,⟨197,1320,2,d196,d198,d1320⟩,⟨859,858,1,d858,d860,d858⟩,⟨199,1320,1,d198,d200,d1320⟩,⟨859,858,2,d858,d860,d858⟩,⟨199,1320,2,d198,d200,d1320⟩,⟨701,1020,1,d700,d702,d1020⟩,⟨859,4,1,d858,d860,d4⟩,⟨271,1452,1,d270,d272,d1452⟩,⟨727,270,1,d726,d728,d270⟩,⟨3,1722,1,d2,d4,d1722⟩,⟨449,828,1,d448,d450,d828⟩] block1704 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1752 : Covered 1752 := advance
  [⟨5,1722,1,d4,d6,d1722⟩,⟨3,1722,1,d2,d4,d1722⟩,⟨7,1722,1,d6,d8,d1722⟩,⟨811,108,1,d810,d812,d108⟩,⟨7,1722,2,d6,d8,d1722⟩,⟨5,1722,1,d4,d6,d1722⟩,⟨701,1032,1,d700,d702,d1032⟩,⟨5,1722,2,d4,d6,d1722⟩,⟨307,1428,1,d306,d308,d1428⟩,⟨7,1722,1,d6,d8,d1722⟩,⟨307,1428,2,d306,d308,d1428⟩,⟨7,1722,2,d6,d8,d1722⟩,⟨17,1722,1,d16,d18,d1722⟩,⟨449,828,4,d448,d450,d828⟩,⟨19,1722,1,d18,d20,d1722⟩,⟨127,1488,1,d126,d128,d1488⟩,⟨19,1722,2,d18,d20,d1722⟩,⟨127,1488,2,d126,d128,d1488⟩,⟨17,1722,3,d16,d18,d1722⟩,⟨5,1722,4,d4,d6,d1722⟩,⟨127,1620,1,d126,d128,d1620⟩,⟨859,30,1,d858,d860,d30⟩,⟨127,1620,2,d126,d128,d1620⟩,⟨461,828,1,d460,d462,d828⟩] block1728 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1776 : Covered 1776 := advance
  [⟨29,1722,1,d28,d30,d1722⟩,⟨461,828,2,d460,d462,d828⟩,⟨31,1722,1,d30,d32,d1722⟩,⟨463,828,1,d462,d464,d828⟩,⟨31,1722,2,d30,d32,d1722⟩,⟨17,1722,1,d16,d18,d1722⟩,⟨929,828,1,d928,d930,d828⟩,⟨17,1722,2,d16,d18,d1722⟩,⟨271,1488,1,d270,d272,d1488⟩,⟨19,1722,1,d18,d20,d1722⟩,⟨271,1488,2,d270,d272,d1488⟩,⟨19,1722,2,d18,d20,d1722⟩,⟨41,1722,1,d40,d42,d1722⟩,⟨461,828,4,d460,d462,d828⟩,⟨463,1302,1,d462,d464,d1302⟩,⟨307,1152,1,d306,d308,d1152⟩,⟨463,1302,2,d462,d464,d1302⟩,⟨881,6,1,d880,d882,d6⟩,⟨449,1320,1,d448,d450,d1320⟩,⟨881,6,2,d880,d882,d6⟩,⟨449,1320,2,d448,d450,d1320⟩,⟨271,1230,1,d270,d272,d1230⟩,⟨271,1488,4,d270,d272,d1488⟩,⟨881,12,1,d880,d882,d12⟩] block1752 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1800 : Covered 1800 := advance
  [⟨449,1320,3,d448,d450,d1320⟩,⟨881,12,2,d880,d882,d12⟩,⟨727,1050,1,d726,d728,d1050⟩,⟨79,1620,1,d78,d80,d1620⟩,⟨727,1050,2,d726,d728,d1050⟩,⟨29,1722,1,d28,d30,d1722⟩,⟨461,1320,1,d460,d462,d1320⟩,⟨29,1722,2,d28,d30,d1722⟩,⟨463,1320,1,d462,d464,d1320⟩,⟨31,1722,1,d30,d32,d1722⟩,⟨463,1320,2,d462,d464,d1320⟩,⟨31,1722,2,d30,d32,d1722⟩,⟨929,858,1,d928,d930,d858⟩,⟨881,12,4,d880,d882,d12⟩,⟨307,1482,1,d306,d308,d1482⟩,⟨379,1032,1,d378,d380,d1032⟩,⟨307,1482,2,d306,d308,d1482⟩,⟨881,30,1,d880,d882,d30⟩,⟨701,1092,1,d700,d702,d1092⟩,⟨881,30,2,d880,d882,d30⟩,⟨307,1488,1,d306,d308,d1488⟩,⟨379,1032,3,d378,d380,d1032⟩,⟨307,1488,2,d306,d308,d1488⟩,⟨89,1620,1,d88,d90,d1620⟩] block1776 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1824 : Covered 1824 := advance
  [⟨701,1092,3,d700,d702,d1092⟩,⟨89,1620,2,d88,d90,d1620⟩,⟨79,1722,1,d78,d80,d1722⟩,⟨727,348,1,d726,d728,d348⟩,⟨79,1722,2,d78,d80,d1722⟩,⟨41,1722,1,d40,d42,d1722⟩,⟨197,1482,7,d196,d198,d1482⟩,⟨41,1722,2,d40,d42,d1722⟩,⟨379,1428,1,d378,d380,d1428⟩,⟨379,1050,1,d378,d380,d1050⟩,⟨379,1428,2,d378,d380,d1428⟩,⟨379,1050,2,d378,d380,d1050⟩,⟨89,1722,1,d88,d90,d1722⟩,⟨89,1620,4,d88,d90,d1620⟩,⟨89,1722,2,d88,d90,d1722⟩,⟨811,192,1,d810,d812,d192⟩,⟨79,1722,4,d78,d80,d1722⟩,⟨811,192,2,d810,d812,d192⟩,⟨197,1620,1,d196,d198,d1620⟩,⟨41,1722,4,d40,d42,d1722⟩,⟨199,1620,1,d198,d200,d1620⟩,⟨811,198,1,d810,d812,d198⟩,⟨199,1620,2,d198,d200,d1620⟩,⟨197,1428,1,d196,d198,d1428⟩] block1800 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1848 : Covered 1848 := advance
  [⟨521,1302,1,d520,d522,d1302⟩,⟨197,1428,2,d196,d198,d1428⟩,⟨967,858,1,d966,d968,d858⟩,⟨199,1428,1,d198,d200,d1428⟩,⟨967,858,2,d966,d968,d858⟩,⟨199,1428,2,d198,d200,d1428⟩,⟨1409,420,1,d1408,d1410,d420⟩,⟨881,6,6,d880,d882,d6⟩,⟨379,1452,1,d378,d380,d1452⟩,⟨271,1290,1,d270,d272,d1290⟩,⟨379,1452,2,d378,d380,d1452⟩,⟨701,432,1,d700,d702,d432⟩,⟨1409,420,3,d1408,d1410,d420⟩,⟨701,432,2,d700,d702,d432⟩,⟨1567,270,1,d1566,d1568,d270⟩,⟨271,1290,3,d270,d272,d1290⟩,⟨1567,270,2,d1566,d1568,d270⟩,⟨701,432,3,d700,d702,d432⟩,⟨521,1320,1,d520,d522,d1320⟩,⟨919,4,1,d918,d920,d4⟩,⟨811,1032,1,d810,d812,d1032⟩,⟨271,1302,1,d270,d272,d1302⟩,⟨811,1032,2,d810,d812,d1032⟩,⟨197,1452,1,d196,d198,d1452⟩] block1824 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1872 : Covered 1872 := advance
  [⟨521,1320,3,d520,d522,d1320⟩,⟨197,1452,2,d196,d198,d1452⟩,⟨127,1722,1,d126,d128,d1722⟩,⟨199,1452,1,d198,d200,d1452⟩,⟨127,1722,2,d126,d128,d1722⟩,⟨521,810,1,d520,d522,d810⟩,⟨701,1152,1,d700,d702,d1152⟩,⟨521,810,2,d520,d522,d810⟩,⟨701,1152,2,d700,d702,d1152⟩,⟨919,18,1,d918,d920,d18⟩,⟨811,1032,4,d810,d812,d1032⟩,⟨919,18,2,d918,d920,d18⟩,⟨1289,570,1,d1288,d1290,d570⟩,⟨197,1452,4,d196,d198,d1452⟩,⟨379,1482,1,d378,d380,d1482⟩,⟨271,1320,1,d270,d272,d1320⟩,⟨379,1482,2,d378,d380,d1482⟩,⟨701,462,1,d700,d702,d462⟩,⟨1289,570,3,d1288,d1290,d570⟩,⟨701,462,2,d700,d702,d462⟩,⟨379,1488,1,d378,d380,d1488⟩,⟨859,150,1,d858,d860,d150⟩,⟨379,1488,2,d378,d380,d1488⟩,⟨521,828,1,d520,d522,d828⟩] block1848 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1896 : Covered 1896 := advance
  [⟨1301,570,1,d1300,d1302,d570⟩,⟨521,828,2,d520,d522,d828⟩,⟨991,882,1,d990,d992,d882⟩,⟨127,1620,1,d126,d128,d1620⟩,⟨3,1872,1,d2,d4,d1872⟩,⟨197,1482,1,d196,d198,d1482⟩,⟨5,1872,1,d4,d6,d1872⟩,⟨3,1872,1,d2,d4,d1872⟩,⟨7,1872,1,d6,d8,d1872⟩,⟨79,1722,1,d78,d80,d1722⟩,⟨7,1872,2,d6,d8,d1872⟩,⟨5,1872,1,d4,d6,d1872⟩,⟨5,1872,3,d4,d6,d1872⟩,⟨5,1872,2,d4,d6,d1872⟩,⟨7,1872,3,d6,d8,d1872⟩,⟨7,1872,1,d6,d8,d1872⟩,⟨991,882,4,d990,d992,d882⟩,⟨929,30,1,d928,d930,d30⟩,⟨17,1872,1,d16,d18,d1872⟩,⟨929,30,2,d928,d930,d30⟩,⟨19,1872,1,d18,d20,d1872⟩,⟨811,270,1,d810,d812,d270⟩,⟨1889,4,1,d1888,d1890,d4⟩,⟨811,270,2,d810,d812,d270⟩] block1872 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1920 : Covered 1920 := advance
  [⟨1889,6,1,d1888,d1890,d6⟩,⟨5,1872,4,d4,d6,d1872⟩,⟨1889,6,2,d1888,d1890,d6⟩,⟨859,180,1,d858,d860,d180⟩,⟨1889,4,3,d1888,d1890,d4⟩,⟨89,1722,1,d88,d90,d1722⟩,⟨29,1872,1,d28,d30,d1872⟩,⟨89,1722,2,d88,d90,d1722⟩,⟨31,1872,1,d30,d32,d1872⟩,⟨307,1290,1,d306,d308,d1290⟩,⟨31,1872,2,d30,d32,d1872⟩,⟨17,1872,1,d16,d18,d1872⟩,⟨1889,18,1,d1888,d1890,d18⟩,⟨17,1872,2,d16,d18,d1872⟩,⟨859,1050,1,d858,d860,d1050⟩,⟨19,1872,1,d18,d20,d1872⟩,⟨859,1050,2,d858,d860,d1050⟩,⟨881,150,1,d880,d882,d150⟩,⟨41,1872,1,d40,d42,d1872⟩,⟨881,150,2,d880,d882,d150⟩,⟨463,1452,1,d462,d464,d1452⟩,⟨307,1302,1,d306,d308,d1302⟩,⟨463,1452,2,d462,d464,d1452⟩,⟨449,1020,1,d448,d450,d1020⟩] block1896 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1944 : Covered 1944 := advance
  [⟨197,1722,1,d196,d198,d1722⟩,⟨449,1020,2,d448,d450,d1020⟩,⟨199,1722,1,d198,d200,d1722⟩,⟨307,1302,3,d306,d308,d1302⟩,⟨199,1722,2,d198,d200,d1722⟩,⟨521,882,1,d520,d522,d882⟩,⟨197,1722,3,d196,d198,d1722⟩,⟨521,882,2,d520,d522,d882⟩,⟨307,1620,1,d306,d308,d1620⟩,⟨859,180,5,d858,d860,d180⟩,⟨307,1620,2,d306,d308,d1620⟩,⟨29,1872,1,d28,d30,d1872⟩,⟨449,1482,1,d448,d450,d1482⟩,⟨29,1872,2,d28,d30,d1872⟩,⟨1471,462,1,d1470,d1472,d462⟩,⟨31,1872,1,d30,d32,d1872⟩,⟨3,1932,1,d2,d4,d1932⟩,⟨31,1872,2,d30,d32,d1872⟩,⟨5,1932,1,d4,d6,d1932⟩,⟨3,1932,1,d2,d4,d1932⟩,⟨7,1932,1,d6,d8,d1932⟩,⟨967,6,1,d966,d968,d6⟩,⟨7,1932,2,d6,d8,d1932⟩,⟨5,1932,1,d4,d6,d1932⟩] block1920 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1968 : Covered 1968 := advance
  [⟨461,1482,1,d460,d462,d1482⟩,⟨5,1932,2,d4,d6,d1932⟩,⟨463,1482,1,d462,d464,d1482⟩,⟨7,1932,1,d6,d8,d1932⟩,⟨463,1482,2,d462,d464,d1482⟩,⟨449,1050,1,d448,d450,d1050⟩,⟨17,1932,1,d16,d18,d1932⟩,⟨449,1050,2,d448,d450,d1050⟩,⟨19,1932,1,d18,d20,d1932⟩,⟨967,18,1,d966,d968,d18⟩,⟨3,1950,1,d2,d4,d1950⟩,⟨41,1872,1,d40,d42,d1872⟩,⟨5,1950,1,d4,d6,d1950⟩,⟨3,1950,1,d2,d4,d1950⟩,⟨7,1950,1,d6,d8,d1950⟩,⟨463,1032,1,d462,d464,d1032⟩,⟨7,1950,2,d6,d8,d1950⟩,⟨5,1950,1,d4,d6,d1950⟩,⟨29,1932,1,d28,d30,d1932⟩,⟨5,1950,2,d4,d6,d1950⟩,⟨31,1932,1,d30,d32,d1932⟩,⟨7,1950,1,d6,d8,d1950⟩,⟨31,1932,2,d30,d32,d1932⟩,⟨17,1932,1,d16,d18,d1932⟩] block1944 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block1992 : Covered 1992 := advance
  [⟨17,1950,1,d16,d18,d1950⟩,⟨17,1932,2,d16,d18,d1932⟩,⟨19,1950,1,d18,d20,d1950⟩,⟨19,1932,1,d18,d20,d1932⟩,⟨19,1950,2,d18,d20,d1950⟩,⟨461,1050,1,d460,d462,d1050⟩,⟨41,1932,1,d40,d42,d1932⟩,⟨461,1050,2,d460,d462,d1050⟩,⟨41,1932,2,d40,d42,d1932⟩,⟨127,1722,1,d126,d128,d1722⟩,⟨31,1932,4,d30,d32,d1932⟩,⟨127,1722,2,d126,d128,d1722⟩,⟨29,1950,1,d28,d30,d1950⟩,⟨17,1932,4,d16,d18,d1932⟩,⟨31,1950,1,d30,d32,d1950⟩,⟨127,1722,3,d126,d128,d1722⟩,⟨31,1950,2,d30,d32,d1950⟩,⟨17,1950,1,d16,d18,d1950⟩,⟨29,1950,3,d28,d30,d1950⟩,⟨991,4,1,d990,d992,d4⟩,⟨967,1020,1,d966,d968,d1020⟩,⟨19,1950,1,d18,d20,d1950⟩,⟨967,1020,2,d966,d968,d1020⟩,⟨29,1932,1,d28,d30,d1932⟩] block1968 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2016 : Covered 2016 := advance
  [⟨41,1950,1,d40,d42,d1950⟩,⟨29,1932,2,d28,d30,d1932⟩,⟨271,1722,1,d270,d272,d1722⟩,⟨31,1932,1,d30,d32,d1932⟩,⟨271,1722,2,d270,d272,d1722⟩,⟨31,1932,2,d30,d32,d1932⟩,⟨1889,108,1,d1888,d1890,d108⟩,⟨17,1950,4,d16,d18,d1950⟩,⟨127,1872,1,d126,d128,d1872⟩,⟨991,18,1,d990,d992,d18⟩,⟨3,1998,1,d2,d4,d1998⟩,⟨701,600,1,d700,d702,d600⟩,⟨5,1998,1,d4,d6,d1998⟩,⟨3,1998,1,d2,d4,d1998⟩,⟨7,1998,1,d6,d8,d1998⟩,⟨967,72,1,d966,d968,d72⟩,⟨7,1998,2,d6,d8,d1998⟩,⟨5,1998,1,d4,d6,d1998⟩,⟨521,1488,1,d520,d522,d1488⟩,⟨5,1998,2,d4,d6,d1998⟩,⟨79,1932,1,d78,d80,d1932⟩,⟨7,1998,1,d6,d8,d1998⟩,⟨79,1932,2,d78,d80,d1932⟩,⟨41,1932,1,d40,d42,d1932⟩] block1992 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2040 : Covered 2040 := advance
  [⟨17,1998,1,d16,d18,d1998⟩,⟨41,1932,2,d40,d42,d1932⟩,⟨19,1998,1,d18,d20,d1998⟩,⟨199,1620,1,d198,d200,d1620⟩,⟨19,1998,2,d18,d20,d1998⟩,⟨199,1620,2,d198,d200,d1620⟩,⟨89,1932,1,d88,d90,d1932⟩,⟨5,1998,4,d4,d6,d1998⟩,⟨991,1032,1,d990,d992,d1032⟩,⟨271,1482,1,d270,d272,d1482⟩,⟨991,1032,2,d990,d992,d1032⟩,⟨271,1482,2,d270,d272,d1482⟩,⟨29,1998,1,d28,d30,d1998⟩,⟨41,1932,4,d40,d42,d1932⟩,⟨31,1998,1,d30,d32,d1998⟩,⟨79,1872,1,d78,d80,d1872⟩,⟨3,2028,1,d2,d4,d2028⟩,⟨17,1998,1,d16,d18,d1998⟩,⟨5,2028,1,d4,d6,d2028⟩,⟨3,2028,1,d2,d4,d2028⟩,⟨7,2028,1,d6,d8,d2028⟩,⟨19,1998,1,d18,d20,d1998⟩,⟨7,2028,2,d6,d8,d2028⟩,⟨5,2028,1,d4,d6,d2028⟩] block2016 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2064 : Covered 2064 := advance
  [⟨41,1998,1,d40,d42,d1998⟩,⟨5,2028,2,d4,d6,d2028⟩,⟨811,1230,1,d810,d812,d1230⟩,⟨7,2028,1,d6,d8,d2028⟩,⟨811,1230,2,d810,d812,d1230⟩,⟨7,2028,2,d6,d8,d2028⟩,⟨17,2028,1,d16,d18,d2028⟩,⟨17,1998,4,d16,d18,d1998⟩,⟨19,2028,1,d18,d20,d2028⟩,⟨379,1290,1,d378,d380,d1290⟩,⟨19,2028,2,d18,d20,d2028⟩,⟨89,1872,1,d88,d90,d1872⟩,⟨1481,570,1,d1480,d1482,d570⟩,⟨89,1872,2,d88,d90,d1872⟩,⟨1483,570,1,d1482,d1484,d570⟩,⟨727,600,1,d726,d728,d600⟩,⟨1483,570,2,d1482,d1484,d570⟩,⟨29,1998,1,d28,d30,d1998⟩,⟨29,2028,1,d28,d30,d2028⟩,⟨29,1998,2,d28,d30,d1998⟩,⟨31,2028,1,d30,d32,d2028⟩,⟨31,1998,1,d30,d32,d1998⟩,⟨31,2028,2,d30,d32,d2028⟩,⟨17,2028,1,d16,d18,d2028⟩] block2040 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2088 : Covered 2088 := advance
  [⟨29,2028,3,d28,d30,d2028⟩,⟨17,2028,2,d16,d18,d2028⟩,⟨31,2028,3,d30,d32,d2028⟩,⟨19,2028,1,d18,d20,d2028⟩,⟨1483,570,4,d1482,d1484,d570⟩,⟨19,2028,2,d18,d20,d2028⟩,⟨41,2028,1,d40,d42,d2028⟩,⟨29,1998,4,d28,d30,d1998⟩,⟨199,1872,1,d198,d200,d1872⟩,⟨19,2028,3,d18,d20,d2028⟩,⟨199,1872,2,d198,d200,d1872⟩,⟨461,1152,1,d460,d462,d1152⟩,⟨1217,858,1,d1216,d1218,d858⟩,⟨461,1152,2,d460,d462,d1152⟩,⟨79,1998,1,d78,d80,d1998⟩,⟨379,1320,1,d378,d380,d1320⟩,⟨79,1998,2,d78,d80,d1998⟩,⟨41,1998,1,d40,d42,d1998⟩,⟨461,1620,1,d460,d462,d1620⟩,⟨41,1998,2,d40,d42,d1998⟩,⟨463,1620,1,d462,d464,d1620⟩,⟨811,462,1,d810,d812,d462⟩,⟨463,1620,2,d462,d464,d1620⟩,⟨29,2028,1,d28,d30,d2028⟩] block2064 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2112 : Covered 2112 := advance
  [⟨89,1998,1,d88,d90,d1998⟩,⟨29,2028,2,d28,d30,d2028⟩,⟨859,1230,1,d858,d860,d1230⟩,⟨31,2028,1,d30,d32,d2028⟩,⟨3,2088,1,d2,d4,d2088⟩,⟨521,1050,1,d520,d522,d1050⟩,⟨5,2088,1,d4,d6,d2088⟩,⟨3,2088,1,d2,d4,d2088⟩,⟨7,2088,1,d6,d8,d2088⟩,⟨307,1482,1,d306,d308,d1482⟩,⟨7,2088,2,d6,d8,d2088⟩,⟨5,2088,1,d4,d6,d2088⟩,⟨1217,882,1,d1216,d1218,d882⟩,⟨5,2088,2,d4,d6,d2088⟩,⟨379,1722,1,d378,d380,d1722⟩,⟨7,2088,1,d6,d8,d2088⟩,⟨379,1722,2,d378,d380,d1722⟩,⟨7,2088,2,d6,d8,d2088⟩,⟨17,2088,1,d16,d18,d2088⟩,⟨521,1050,4,d520,d522,d1050⟩,⟨19,2088,1,d18,d20,d2088⟩,⟨79,1950,1,d78,d80,d1950⟩,⟨19,2088,2,d18,d20,d2088⟩,⟨41,2028,1,d40,d42,d2028⟩] block2088 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2136 : Covered 2136 := advance
  [⟨881,1230,1,d880,d882,d1230⟩,⟨41,2028,2,d40,d42,d2028⟩,⟨811,1302,1,d810,d812,d1302⟩,⟨727,660,1,d726,d728,d660⟩,⟨3,2112,1,d2,d4,d2112⟩,⟨197,1722,1,d196,d198,d1722⟩,⟨5,2112,1,d4,d6,d2112⟩,⟨3,2112,1,d2,d4,d2112⟩,⟨7,2112,1,d6,d8,d2112⟩,⟨199,1722,1,d198,d200,d1722⟩,⟨7,2112,2,d6,d8,d2112⟩,⟨5,2112,1,d4,d6,d2112⟩,⟨5,2112,3,d4,d6,d2112⟩,⟨5,2112,2,d4,d6,d2112⟩,⟨127,1998,1,d126,d128,d1998⟩,⟨7,2112,1,d6,d8,d2112⟩,⟨127,1998,2,d126,d128,d1998⟩,⟨89,1950,1,d88,d90,d1950⟩,⟨17,2112,1,d16,d18,d2112⟩,⟨89,1950,2,d88,d90,d1950⟩,⟨19,2112,1,d18,d20,d2112⟩,⟨967,198,1,d966,d968,d198⟩,⟨3,2130,1,d2,d4,d2130⟩,⟨521,1092,1,d520,d522,d1092⟩] block2112 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2160 : Covered 2160 := advance
  [⟨5,2130,1,d4,d6,d2130⟩,⟨3,2130,1,d2,d4,d2130⟩,⟨7,2130,1,d6,d8,d2130⟩,⟨859,420,1,d858,d860,d420⟩,⟨7,2130,2,d6,d8,d2130⟩,⟨5,2130,1,d4,d6,d2130⟩,⟨29,2112,1,d28,d30,d2112⟩,⟨5,2130,2,d4,d6,d2130⟩,⟨31,2112,1,d30,d32,d2112⟩,⟨7,2130,1,d6,d8,d2130⟩,⟨3,2142,1,d2,d4,d2142⟩,⟨17,2112,1,d16,d18,d2112⟩,⟨5,2142,1,d4,d6,d2142⟩,⟨3,2142,1,d2,d4,d2142⟩,⟨7,2142,1,d6,d8,d2142⟩,⟨19,2112,1,d18,d20,d2112⟩,⟨7,2142,2,d6,d8,d2142⟩,⟨5,2142,1,d4,d6,d2142⟩,⟨41,2112,1,d40,d42,d2112⟩,⟨5,2142,2,d4,d6,d2142⟩,⟨127,2028,1,d126,d128,d2028⟩,⟨7,2142,1,d6,d8,d2142⟩,⟨127,2028,2,d126,d128,d2028⟩,⟨7,2142,2,d6,d8,d2142⟩] block2136 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2184 : Covered 2184 := advance
  [⟨17,2142,1,d16,d18,d2142⟩,⟨17,2112,4,d16,d18,d2112⟩,⟨19,2142,1,d18,d20,d2142⟩,⟨271,1620,1,d270,d272,d1620⟩,⟨19,2142,2,d18,d20,d2142⟩,⟨17,2130,1,d16,d18,d2130⟩,⟨17,2142,3,d16,d18,d2142⟩,⟨17,2130,2,d16,d18,d2130⟩,⟨79,2088,1,d78,d80,d2088⟩,⟨19,2130,1,d18,d20,d2130⟩,⟨79,2088,2,d78,d80,d2088⟩,⟨29,2112,1,d28,d30,d2112⟩,⟨29,2142,1,d28,d30,d2142⟩,⟨29,2112,2,d28,d30,d2112⟩,⟨31,2142,1,d30,d32,d2142⟩,⟨31,2112,1,d30,d32,d2112⟩,⟨31,2142,2,d30,d32,d2142⟩,⟨17,2142,1,d16,d18,d2142⟩,⟨89,2088,1,d88,d90,d2088⟩,⟨17,2142,2,d16,d18,d2142⟩,⟨307,1872,1,d306,d308,d1872⟩,⟨19,2142,1,d18,d20,d2142⟩,⟨307,1872,2,d306,d308,d1872⟩,⟨881,420,1,d880,d882,d420⟩] block2160 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2208 : Covered 2208 := advance
  [⟨41,2142,1,d40,d42,d2142⟩,⟨881,420,2,d880,d882,d420⟩,⟨463,1722,1,d462,d464,d1722⟩,⟨79,2028,1,d78,d80,d2028⟩,⟨463,1722,2,d462,d464,d1722⟩,⟨29,2130,1,d28,d30,d2130⟩,⟨701,1488,1,d700,d702,d1488⟩,⟨29,2130,2,d28,d30,d2130⟩,⟨79,2112,1,d78,d80,d2112⟩,⟨31,2130,1,d30,d32,d2130⟩,⟨79,2112,2,d78,d80,d2112⟩,⟨41,2112,1,d40,d42,d2112⟩,⟨197,1998,1,d196,d198,d1998⟩,⟨41,2112,2,d40,d42,d2112⟩,⟨199,1998,1,d198,d200,d1998⟩,⟨31,2130,3,d30,d32,d2130⟩,⟨199,1998,2,d198,d200,d1998⟩,⟨29,2142,1,d28,d30,d2142⟩,⟨89,2112,1,d88,d90,d2112⟩,⟨29,2142,2,d28,d30,d2142⟩,⟨271,1932,1,d270,d272,d1932⟩,⟨31,2142,1,d30,d32,d2142⟩,⟨271,1932,2,d270,d272,d1932⟩,⟨89,2028,1,d88,d90,d2028⟩] block2184 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2232 : Covered 2232 := advance
  [⟨89,2112,3,d88,d90,d2112⟩,⟨89,2028,2,d88,d90,d2028⟩,⟨79,2130,1,d78,d80,d2130⟩,⟨379,1452,1,d378,d380,d1452⟩,⟨79,2130,2,d78,d80,d2130⟩,⟨41,2130,1,d40,d42,d2130⟩,⟨41,2142,5,d40,d42,d2142⟩,⟨41,2130,2,d40,d42,d2130⟩,⟨127,2088,1,d126,d128,d2088⟩,⟨463,1290,1,d462,d464,d1290⟩,⟨127,2088,2,d126,d128,d2088⟩,⟨449,1320,1,d448,d450,d1320⟩,⟨89,2130,1,d88,d90,d2130⟩,⟨449,1320,2,d448,d450,d1320⟩,⟨79,2142,1,d78,d80,d2142⟩,⟨811,600,1,d810,d812,d600⟩,⟨79,2142,2,d78,d80,d2142⟩,⟨41,2142,1,d40,d42,d2142⟩,⟨197,2028,1,d196,d198,d2028⟩,⟨41,2142,2,d40,d42,d2142⟩,⟨199,2028,1,d198,d200,d2028⟩,⟨463,1302,1,d462,d464,d1302⟩,⟨199,2028,2,d198,d200,d2028⟩,⟨701,828,1,d700,d702,d828⟩] block2208 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2256 : Covered 2256 := advance
  [⟨89,2142,1,d88,d90,d2142⟩,⟨701,828,2,d700,d702,d828⟩,⟨89,2142,2,d88,d90,d2142⟩,⟨307,1620,1,d306,d308,d1620⟩,⟨79,2142,4,d78,d80,d2142⟩,⟨307,1620,2,d306,d308,d1620⟩,⟨1217,1020,1,d1216,d1218,d1020⟩,⟨41,2142,4,d40,d42,d2142⟩,⟨127,2112,1,d126,d128,d2112⟩,⟨379,1482,1,d378,d380,d1482⟩,⟨127,2112,2,d126,d128,d2112⟩,⟨461,1320,1,d460,d462,d1320⟩,⟨521,1722,1,d520,d522,d1722⟩,⟨461,1320,2,d460,d462,d1320⟩,⟨521,1722,2,d520,d522,d1722⟩,⟨79,2088,1,d78,d80,d2088⟩,⟨463,1722,6,d462,d464,d1722⟩,⟨79,2088,2,d78,d80,d2088⟩,⟨929,1320,1,d928,d930,d1320⟩,⟨29,2130,6,d28,d30,d2130⟩,⟨379,1872,1,d378,d380,d1872⟩,⟨127,1998,1,d126,d128,d1998⟩,⟨379,1872,2,d378,d380,d1872⟩,⟨127,1998,2,d126,d128,d1998⟩] block2232 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2280 : Covered 2280 := advance
  [⟨929,1320,3,d928,d930,d1320⟩,⟨461,1320,4,d460,d462,d1320⟩,⟨127,2130,1,d126,d128,d2130⟩,⟨919,420,1,d918,d920,d420⟩,⟨127,2130,2,d126,d128,d2130⟩,⟨701,858,1,d700,d702,d858⟩,⟨89,2142,5,d88,d90,d2142⟩,⟨701,858,2,d700,d702,d858⟩,⟨811,1452,1,d810,d812,d1452⟩,⟨271,1722,1,d270,d272,d1722⟩,⟨811,1452,2,d810,d812,d1452⟩,⟨89,2088,1,d88,d90,d2088⟩,⟨1217,1050,1,d1216,d1218,d1050⟩,⟨89,2088,2,d88,d90,d2088⟩,⟨127,2142,1,d126,d128,d2142⟩,⟨79,2112,1,d78,d80,d2112⟩,⟨3,2268,1,d2,d4,d2268⟩,⟨521,1230,1,d520,d522,d1230⟩,⟨5,2268,1,d4,d6,d2268⟩,⟨3,2268,1,d2,d4,d2268⟩,⟨7,2268,1,d6,d8,d2268⟩,⟨3,2268,2,d2,d4,d2268⟩,⟨7,2268,2,d6,d8,d2268⟩,⟨5,2268,1,d4,d6,d2268⟩] block2256 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2304 : Covered 2304 := advance
  [⟨2129,150,1,d2128,d2130,d150⟩,⟨5,2268,2,d4,d6,d2268⟩,⟨991,1290,1,d990,d992,d1290⟩,⟨7,2268,1,d6,d8,d2268⟩,⟨991,1290,2,d990,d992,d1290⟩,⟨701,882,1,d700,d702,d882⟩,⟨17,2268,1,d16,d18,d2268⟩,⟨701,882,2,d700,d702,d882⟩,⟨19,2268,1,d18,d20,d2268⟩,⟨79,2130,1,d78,d80,d2130⟩,⟨19,2268,2,d18,d20,d2268⟩,⟨89,2112,1,d88,d90,d2112⟩,⟨1409,882,1,d1408,d1410,d882⟩,⟨89,2112,2,d88,d90,d2112⟩,⟨811,1482,1,d810,d812,d1482⟩,⟨991,312,1,d990,d992,d312⟩,⟨811,1482,2,d810,d812,d1482⟩,⟨991,312,2,d990,d992,d312⟩,⟨29,2268,1,d28,d30,d2268⟩,⟨701,882,4,d700,d702,d882⟩,⟨31,2268,1,d30,d32,d2268⟩,⟨79,2142,1,d78,d80,d2142⟩,⟨31,2268,2,d30,d32,d2268⟩,⟨17,2268,1,d16,d18,d2268⟩] block2280 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2328 : Covered 2328 := advance
  [⟨29,2268,3,d28,d30,d2268⟩,⟨17,2268,2,d16,d18,d2268⟩,⟨307,1998,1,d306,d308,d1998⟩,⟨19,2268,1,d18,d20,d2268⟩,⟨307,1998,2,d306,d308,d1998⟩,⟨89,2130,1,d88,d90,d2130⟩,⟨41,2268,1,d40,d42,d2268⟩,⟨89,2130,2,d88,d90,d2130⟩,⟨199,2112,1,d198,d200,d2112⟩,⟨727,858,1,d726,d728,d858⟩,⟨3,2310,1,d2,d4,d2310⟩,⟨727,858,2,d726,d728,d858⟩,⟨5,2310,1,d4,d6,d2310⟩,⟨3,2310,1,d2,d4,d2310⟩,⟨7,2310,1,d6,d8,d2310⟩,⟨859,600,1,d858,d860,d600⟩,⟨7,2310,2,d6,d8,d2310⟩,⟨5,2310,1,d4,d6,d2310⟩,⟨449,1872,1,d448,d450,d1872⟩,⟨5,2310,2,d4,d6,d2310⟩,⟨1231,1092,1,d1230,d1232,d1092⟩,⟨7,2310,1,d6,d8,d2310⟩,⟨1231,1092,2,d1230,d1232,d1092⟩,⟨29,2268,1,d28,d30,d2268⟩] block2304 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2352 : Covered 2352 := advance
  [⟨17,2310,1,d16,d18,d2310⟩,⟨29,2268,2,d28,d30,d2268⟩,⟨19,2310,1,d18,d20,d2310⟩,⟨31,2268,1,d30,d32,d2268⟩,⟨19,2310,2,d18,d20,d2310⟩,⟨521,1290,1,d520,d522,d1290⟩,⟨461,1872,1,d460,d462,d1872⟩,⟨521,1290,2,d520,d522,d1290⟩,⟨307,2028,1,d306,d308,d2028⟩,⟨307,1722,1,d306,d308,d1722⟩,⟨307,2028,2,d306,d308,d2028⟩,⟨307,1722,2,d306,d308,d1722⟩,⟨29,2310,1,d28,d30,d2310⟩,⟨29,2268,4,d28,d30,d2268⟩,⟨31,2310,1,d30,d32,d2310⟩,⟨127,2088,1,d126,d128,d2088⟩,⟨3,2340,1,d2,d4,d2340⟩,⟨17,2310,1,d16,d18,d2310⟩,⟨5,2340,1,d4,d6,d2340⟩,⟨3,2340,1,d2,d4,d2340⟩,⟨7,2340,1,d6,d8,d2340⟩,⟨19,2310,1,d18,d20,d2310⟩,⟨7,2340,2,d6,d8,d2340⟩,⟨5,2340,1,d4,d6,d2340⟩] block2328 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2376 : Covered 2376 := advance
  [⟨41,2310,1,d40,d42,d2310⟩,⟨5,2340,2,d4,d6,d2340⟩,⟨1471,882,1,d1470,d1472,d882⟩,⟨7,2340,1,d6,d8,d2340⟩,⟨1471,882,2,d1470,d1472,d882⟩,⟨7,2340,2,d6,d8,d2340⟩,⟨17,2340,1,d16,d18,d2340⟩,⟨17,2310,4,d16,d18,d2310⟩,⟨19,2340,1,d18,d20,d2340⟩,⟨919,522,1,d918,d920,d522⟩,⟨19,2340,2,d18,d20,d2340⟩,⟨521,1320,1,d520,d522,d1320⟩,⟨881,1482,1,d880,d882,d1482⟩,⟨521,1320,2,d520,d522,d1320⟩,⟨1483,882,1,d1482,d1484,d882⟩,⟨127,2112,1,d126,d128,d2112⟩,⟨1483,882,2,d1482,d1484,d882⟩,⟨29,2310,1,d28,d30,d2310⟩,⟨29,2340,1,d28,d30,d2340⟩,⟨29,2310,2,d28,d30,d2310⟩,⟨31,2340,1,d30,d32,d2340⟩,⟨31,2310,1,d30,d32,d2310⟩,⟨31,2340,2,d30,d32,d2340⟩,⟨17,2340,1,d16,d18,d2340⟩] block2352 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2400 : Covered 2400 := advance
  [⟨29,2340,3,d28,d30,d2340⟩,⟨17,2340,2,d16,d18,d2340⟩,⟨379,1998,1,d378,d380,d1998⟩,⟨19,2340,1,d18,d20,d2340⟩,⟨379,1998,2,d378,d380,d1998⟩,⟨449,1482,1,d448,d450,d1482⟩,⟨41,2340,1,d40,d42,d2340⟩,⟨449,1482,2,d448,d450,d1482⟩,⟨271,2112,1,d270,d272,d2112⟩,⟨127,2130,1,d126,d128,d2130⟩,⟨271,2112,2,d270,d272,d2112⟩,⟨449,1488,1,d448,d450,d1488⟩,⟨41,2340,3,d40,d42,d2340⟩,⟨449,1488,2,d448,d450,d1488⟩,⟨79,2310,1,d78,d80,d2310⟩,⟨127,2130,3,d126,d128,d2130⟩,⟨79,2310,2,d78,d80,d2310⟩,⟨41,2310,1,d40,d42,d2310⟩,⟨461,1932,1,d460,d462,d1932⟩,⟨41,2310,2,d40,d42,d2310⟩,⟨127,2268,1,d126,d128,d2268⟩,⟨127,2142,1,d126,d128,d2142⟩,⟨2393,4,1,d2392,d2394,d4⟩,⟨29,2340,1,d28,d30,d2340⟩] block2376 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2424 : Covered 2424 := advance
  [⟨89,2310,1,d88,d90,d2310⟩,⟨29,2340,2,d28,d30,d2340⟩,⟨271,2130,1,d270,d272,d2130⟩,⟨31,2340,1,d30,d32,d2340⟩,⟨271,2130,2,d270,d272,d2130⟩,⟨461,1482,1,d460,d462,d1482⟩,⟨2393,12,1,d2392,d2394,d12⟩,⟨461,1482,2,d460,d462,d1482⟩,⟨379,2028,1,d378,d380,d2028⟩,⟨463,1482,1,d462,d464,d1482⟩,⟨379,2028,2,d378,d380,d2028⟩,⟨461,1488,1,d460,d462,d1488⟩,⟨461,1950,1,d460,d462,d1950⟩,⟨461,1488,2,d460,d462,d1488⟩,⟨271,2142,1,d270,d272,d2142⟩,⟨271,1872,1,d270,d272,d1872⟩,⟨271,2142,2,d270,d272,d2142⟩,⟨271,1872,2,d270,d272,d1872⟩,⟨929,1488,1,d928,d930,d1488⟩,⟨461,1482,4,d460,d462,d1482⟩,⟨79,2340,1,d78,d80,d2340⟩,⟨271,1872,3,d270,d272,d1872⟩,⟨79,2340,2,d78,d80,d2340⟩,⟨41,2340,1,d40,d42,d2340⟩] block2400 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2448 : Covered 2448 := advance
  [⟨701,1722,1,d700,d702,d1722⟩,⟨41,2340,2,d40,d42,d2340⟩,⟨1567,858,1,d1566,d1568,d858⟩,⟨79,2268,1,d78,d80,d2268⟩,⟨1567,858,2,d1566,d1568,d858⟩,⟨929,570,1,d928,d930,d570⟩,⟨89,2340,1,d88,d90,d2340⟩,⟨929,570,2,d928,d930,d570⟩,⟨811,1620,1,d810,d812,d1620⟩,⟨811,810,1,d810,d812,d810⟩,⟨811,1620,2,d810,d812,d1620⟩,⟨701,1032,1,d700,d702,d1032⟩,⟨2393,42,1,d2392,d2394,d42⟩,⟨701,1032,2,d700,d702,d1032⟩,⟨127,2310,1,d126,d128,d2310⟩,⟨919,600,1,d918,d920,d600⟩,⟨127,2310,2,d126,d128,d2310⟩,⟨1217,6,1,d1216,d1218,d6⟩,⟨1289,1152,1,d1288,d1290,d1152⟩,⟨1217,6,2,d1216,d1218,d6⟩,⟨991,1452,1,d990,d992,d1452⟩,⟨991,462,1,d990,d992,d462⟩,⟨2441,4,1,d2440,d2442,d4⟩,⟨89,2268,1,d88,d90,d2268⟩] block2424 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2472 : Covered 2472 := advance
  [⟨449,1998,1,d448,d450,d1998⟩,⟨89,2268,2,d88,d90,d2268⟩,⟨307,2142,1,d306,d308,d2142⟩,⟨811,828,1,d810,d812,d828⟩,⟨307,2142,2,d306,d308,d2142⟩,⟨701,1050,1,d700,d702,d1050⟩,⟨521,1932,1,d520,d522,d1932⟩,⟨701,1050,2,d700,d702,d1050⟩,⟨967,1488,1,d966,d968,d1488⟩,⟨967,522,1,d966,d968,d522⟩,⟨967,1488,2,d966,d968,d1488⟩,⟨929,600,1,d928,d930,d600⟩,⟨461,1998,1,d460,d462,d1998⟩,⟨929,600,2,d928,d930,d600⟩,⟨463,1998,1,d462,d464,d1998⟩,⟨967,522,3,d966,d968,d522⟩,⟨463,1998,2,d462,d464,d1998⟩,⟨1217,30,1,d1216,d1218,d30⟩,⟨197,2268,1,d196,d198,d2268⟩,⟨1231,4,1,d1230,d1232,d4⟩,⟨127,2340,1,d126,d128,d2340⟩,⟨79,2310,1,d78,d80,d2310⟩,⟨127,2340,2,d126,d128,d2340⟩,⟨521,1428,1,d520,d522,d1428⟩] block2448 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2496 : Covered 2496 := advance
  [⟨521,1950,1,d520,d522,d1950⟩,⟨521,1428,2,d520,d522,d1428⟩,⟨991,1482,1,d990,d992,d1482⟩,⟨271,1932,1,d270,d272,d1932⟩,⟨991,1482,2,d990,d992,d1482⟩,⟨1217,42,1,d1216,d1218,d42⟩,⟨449,2028,1,d448,d450,d2028⟩,⟨1217,42,2,d1216,d1218,d42⟩,⟨859,1620,1,d858,d860,d1620⟩,⟨379,1722,1,d378,d380,d1722⟩,⟨859,1620,2,d858,d860,d1620⟩,⟨197,2088,1,d196,d198,d2088⟩,⟨2441,42,1,d2440,d2442,d42⟩,⟨197,2088,2,d196,d198,d2088⟩,⟨2441,42,2,d2440,d2442,d42⟩,⟨199,2088,1,d198,d200,d2088⟩,⟨991,1482,4,d990,d992,d1482⟩,⟨89,2310,1,d88,d90,d2310⟩,⟨461,2028,1,d460,d462,d2028⟩,⟨89,2310,2,d88,d90,d2310⟩,⟨379,2112,1,d378,d380,d2112⟩,⟨271,1950,1,d270,d272,d1950⟩,⟨379,2112,2,d378,d380,d2112⟩,⟨521,1452,1,d520,d522,d1452⟩] block2472 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2520 : Covered 2520 := advance
  [⟨461,2028,3,d460,d462,d2028⟩,⟨521,1452,2,d520,d522,d1452⟩,⟨379,2112,3,d378,d380,d2112⟩,⟨79,2340,1,d78,d80,d2340⟩,⟨127,2310,6,d126,d128,d2310⟩,⟨79,2340,2,d78,d80,d2340⟩,⟨881,1620,1,d880,d882,d1620⟩,⟨89,2310,4,d88,d90,d2310⟩,⟨1471,1032,1,d1470,d1472,d1032⟩,⟨727,1050,1,d726,d728,d1050⟩,⟨1471,1032,2,d1470,d1472,d1032⟩,⟨197,2112,1,d196,d198,d2112⟩,⟨197,2310,1,d196,d198,d2310⟩,⟨197,2112,2,d196,d198,d2112⟩,⟨199,2310,1,d198,d200,d2310⟩,⟨199,2112,1,d198,d200,d2112⟩,⟨199,2310,2,d198,d200,d2310⟩,⟨199,2112,2,d198,d200,d2112⟩,⟨1481,1032,1,d1480,d1482,d1032⟩,⟨701,1050,6,d700,d702,d1050⟩,⟨1483,1032,1,d1482,d1484,d1032⟩,⟨199,2112,3,d198,d200,d2112⟩,⟨1483,1032,2,d1482,d1484,d1032⟩,⟨89,2340,1,d88,d90,d2340⟩] block2496 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2544 : Covered 2544 := advance
  [⟨521,1998,1,d520,d522,d1998⟩,⟨89,2340,2,d88,d90,d2340⟩,⟨379,2142,1,d378,d380,d2142⟩,⟨127,2268,1,d126,d128,d2268⟩,⟨379,2142,2,d378,d380,d2142⟩,⟨197,2130,1,d196,d198,d2130⟩,⟨521,1998,3,d520,d522,d1998⟩,⟨197,2130,2,d196,d198,d2130⟩,⟨379,2142,3,d378,d380,d2142⟩,⟨199,2130,1,d198,d200,d2130⟩,⟨1483,1032,4,d1482,d1484,d1032⟩,⟨521,1488,1,d520,d522,d1488⟩,⟨1301,1230,1,d1300,d1302,d1230⟩,⟨521,1488,2,d520,d522,d1488⟩,⟨811,1722,1,d810,d812,d1722⟩,⟨967,600,1,d966,d968,d600⟩,⟨811,1722,2,d810,d812,d1722⟩,⟨197,2142,1,d196,d198,d2142⟩,⟨197,2340,1,d196,d198,d2340⟩,⟨197,2142,2,d196,d198,d2142⟩,⟨199,2340,1,d198,d200,d2340⟩,⟨199,2142,1,d198,d200,d2142⟩,⟨199,2340,2,d198,d200,d2340⟩,⟨461,1620,1,d460,d462,d1620⟩] block2520 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2568 : Covered 2568 := advance
  [⟨2393,150,1,d2392,d2394,d150⟩,⟨461,1620,2,d460,d462,d1620⟩,⟨2393,150,2,d2392,d2394,d150⟩,⟨307,1932,1,d306,d308,d1932⟩,⟨811,1722,4,d810,d812,d1722⟩,⟨307,1932,2,d306,d308,d1932⟩,⟨461,2088,1,d460,d462,d2088⟩,⟨197,2142,4,d196,d198,d2142⟩,⟨463,2088,1,d462,d464,d2088⟩,⟨991,570,1,d990,d992,d570⟩,⟨3,2550,1,d2,d4,d2550⟩,⟨701,1152,1,d700,d702,d1152⟩,⟨5,2550,1,d4,d6,d2550⟩,⟨3,2550,1,d2,d4,d2550⟩,⟨7,2550,1,d6,d8,d2550⟩,⟨3,2550,2,d2,d4,d2550⟩,⟨7,2550,2,d6,d8,d2550⟩,⟨5,2550,1,d4,d6,d2550⟩,⟨449,2112,1,d448,d450,d2112⟩,⟨5,2550,2,d4,d6,d2550⟩,⟨1471,1092,1,d1470,d1472,d1092⟩,⟨7,2550,1,d6,d8,d2550⟩,⟨1471,1092,2,d1470,d1472,d1092⟩,⟨7,2550,2,d6,d8,d2550⟩] block2544 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2592 : Covered 2592 := advance
  [⟨17,2550,1,d16,d18,d2550⟩,⟨701,1152,4,d700,d702,d1152⟩,⟨19,2550,1,d18,d20,d2550⟩,⟨271,2028,1,d270,d272,d2028⟩,⟨19,2550,2,d18,d20,d2550⟩,⟨881,810,1,d880,d882,d810⟩,⟨461,2112,1,d460,d462,d2112⟩,⟨881,810,2,d880,d882,d810⟩,⟨307,2268,1,d306,d308,d2268⟩,⟨859,858,1,d858,d860,d858⟩,⟨307,2268,2,d306,d308,d2268⟩,⟨859,858,2,d858,d860,d858⟩,⟨29,2550,1,d28,d30,d2550⟩,⟨89,2340,6,d88,d90,d2340⟩,⟨31,2550,1,d30,d32,d2550⟩,⟨991,600,1,d990,d992,d600⟩,⟨31,2550,2,d30,d32,d2550⟩,⟨17,2550,1,d16,d18,d2550⟩,⟨2393,192,1,d2392,d2394,d192⟩,⟨17,2550,2,d16,d18,d2550⟩,⟨967,1620,1,d966,d968,d1620⟩,⟨19,2550,1,d18,d20,d2550⟩,⟨967,1620,2,d966,d968,d1620⟩,⟨881,828,1,d880,d882,d828⟩] block2568 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2616 : Covered 2616 := advance
  [⟨41,2550,1,d40,d42,d2550⟩,⟨881,828,2,d880,d882,d828⟩,⟨463,2130,1,d462,d464,d2130⟩,⟨127,2340,1,d126,d128,d2340⟩,⟨3,2592,1,d2,d4,d2592⟩,⟨1289,18,1,d1288,d1290,d18⟩,⟨5,2592,1,d4,d6,d2592⟩,⟨3,2592,1,d2,d4,d2592⟩,⟨7,2592,1,d6,d8,d2592⟩,⟨859,882,1,d858,d860,d882⟩,⟨7,2592,2,d6,d8,d2592⟩,⟨5,2592,1,d4,d6,d2592⟩,⟨461,2142,1,d460,d462,d2142⟩,⟨5,2592,2,d4,d6,d2592⟩,⟨463,2142,1,d462,d464,d2142⟩,⟨7,2592,1,d6,d8,d2592⟩,⟨463,2142,2,d462,d464,d2142⟩,⟨29,2550,1,d28,d30,d2550⟩,⟨17,2592,1,d16,d18,d2592⟩,⟨29,2550,2,d28,d30,d2550⟩,⟨19,2592,1,d18,d20,d2592⟩,⟨31,2550,1,d30,d32,d2550⟩,⟨19,2592,2,d18,d20,d2592⟩,⟨1217,180,1,d1216,d1218,d180⟩] block2592 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2640 : Covered 2640 := advance
  [⟨17,2592,3,d16,d18,d2592⟩,⟨1217,180,2,d1216,d1218,d180⟩,⟨307,2310,1,d306,d308,d2310⟩,⟨31,2550,3,d30,d32,d2550⟩,⟨307,2310,2,d306,d308,d2310⟩,⟨449,1722,1,d448,d450,d1722⟩,⟨29,2592,1,d28,d30,d2592⟩,⟨449,1722,2,d448,d450,d1722⟩,⟨31,2592,1,d30,d32,d2592⟩,⟨127,2340,5,d126,d128,d2340⟩,⟨31,2592,2,d30,d32,d2592⟩,⟨17,2592,1,d16,d18,d2592⟩,⟨29,2592,3,d28,d30,d2592⟩,⟨17,2592,2,d16,d18,d2592⟩,⟨79,2550,1,d78,d80,d2550⟩,⟨19,2592,1,d18,d20,d2592⟩,⟨79,2550,2,d78,d80,d2550⟩,⟨41,2550,1,d40,d42,d2550⟩,⟨41,2592,1,d40,d42,d2592⟩,⟨41,2550,2,d40,d42,d2550⟩,⟨1483,1152,1,d1482,d1484,d1152⟩,⟨19,2592,3,d18,d20,d2592⟩,⟨1483,1152,2,d1482,d1484,d1152⟩,⟨1289,60,1,d1288,d1290,d60⟩] block2616 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2664 : Covered 2664 := advance
  [⟨89,2550,1,d88,d90,d2550⟩,⟨1289,60,2,d1288,d1290,d60⟩,⟨919,1722,1,d918,d920,d1722⟩,⟨307,2028,1,d306,d308,d2028⟩,⟨919,1722,2,d918,d920,d1722⟩,⟨461,1722,1,d460,d462,d1722⟩,⟨1217,1428,1,d1216,d1218,d1428⟩,⟨461,1722,2,d460,d462,d1722⟩,⟨307,2340,1,d306,d308,d2340⟩,⟨463,1722,1,d462,d464,d1722⟩,⟨307,2340,2,d306,d308,d2340⟩,⟨29,2592,1,d28,d30,d2592⟩,⟨521,2130,1,d520,d522,d2130⟩,⟨29,2592,2,d28,d30,d2592⟩,⟨521,2130,2,d520,d522,d2130⟩,⟨31,2592,1,d30,d32,d2592⟩,⟨919,1722,4,d918,d920,d1722⟩,⟨31,2592,2,d30,d32,d2592⟩,⟨2549,108,1,d2548,d2550,d108⟩,⟨461,1722,4,d460,d462,d1722⟩,⟨727,1932,1,d726,d728,d1932⟩,⟨1231,198,1,d1230,d1232,d198⟩,⟨727,1932,2,d726,d728,d1932⟩,⟨197,2268,1,d196,d198,d2268⟩] block2640 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2688 : Covered 2688 := advance
  [⟨521,2142,1,d520,d522,d2142⟩,⟨197,2268,2,d196,d198,d2268⟩,⟨521,2142,2,d520,d522,d2142⟩,⟨199,2268,1,d198,d200,d2268⟩,⟨463,2142,6,d462,d464,d2142⟩,⟨929,810,1,d928,d930,d810⟩,⟨1217,1452,1,d1216,d1218,d1452⟩,⟨929,810,2,d928,d930,d810⟩,⟨79,2592,1,d78,d80,d2592⟩,⟨271,2130,1,d270,d272,d2130⟩,⟨79,2592,2,d78,d80,d2592⟩,⟨41,2592,1,d40,d42,d2592⟩,⟨1217,1452,3,d1216,d1218,d1452⟩,⟨41,2592,2,d40,d42,d2592⟩,⟨127,2550,1,d126,d128,d2550⟩,⟨271,2130,3,d270,d272,d2130⟩,⟨127,2550,2,d126,d128,d2550⟩,⟨41,2592,3,d40,d42,d2592⟩,⟨89,2592,1,d88,d90,d2592⟩,⟨929,810,4,d928,d930,d810⟩,⟨811,1872,1,d810,d812,d1872⟩,⟨271,2142,1,d270,d272,d2142⟩,⟨811,1872,2,d810,d812,d1872⟩,⟨929,828,1,d928,d930,d828⟩] block2664 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2712 : Covered 2712 := advance
  [⟨89,2592,3,d88,d90,d2592⟩,⟨929,828,2,d928,d930,d828⟩,⟨379,2310,1,d378,d380,d2310⟩,⟨379,1932,1,d378,d380,d1932⟩,⟨3,2688,1,d2,d4,d2688⟩,⟨701,1290,1,d700,d702,d1290⟩,⟨5,2688,1,d4,d6,d2688⟩,⟨3,2688,1,d2,d4,d2688⟩,⟨7,2688,1,d6,d8,d2688⟩,⟨919,858,1,d918,d920,d858⟩,⟨7,2688,2,d6,d8,d2688⟩,⟨5,2688,1,d4,d6,d2688⟩,⟨701,1998,1,d700,d702,d1998⟩,⟨5,2688,2,d4,d6,d2688⟩,⟨1471,1230,1,d1470,d1472,d1230⟩,⟨7,2688,1,d6,d8,d2688⟩,⟨1471,1230,2,d1470,d1472,d1230⟩,⟨197,2310,1,d196,d198,d2310⟩,⟨17,2688,1,d16,d18,d2688⟩,⟨197,2310,2,d196,d198,d2310⟩,⟨19,2688,1,d18,d20,d2688⟩,⟨79,2550,1,d78,d80,d2550⟩,⟨19,2688,2,d18,d20,d2688⟩,⟨1301,108,1,d1300,d1302,d108⟩] block2688 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2736 : Covered 2736 := advance
  [⟨1409,1302,1,d1408,d1410,d1302⟩,⟨1301,108,2,d1300,d1302,d108⟩,⟨991,1722,1,d990,d992,d1722⟩,⟨811,1092,1,d810,d812,d1092⟩,⟨991,1722,2,d990,d992,d1722⟩,⟨929,858,1,d928,d930,d858⟩,⟨29,2688,1,d28,d30,d2688⟩,⟨929,858,2,d928,d930,d858⟩,⟨31,2688,1,d30,d32,d2688⟩,⟨919,882,1,d918,d920,d882⟩,⟨31,2688,2,d30,d32,d2688⟩,⟨17,2688,1,d16,d18,d2688⟩,⟨29,2688,3,d28,d30,d2688⟩,⟨17,2688,2,d16,d18,d2688⟩,⟨727,1998,1,d726,d728,d1998⟩,⟨19,2688,1,d18,d20,d2688⟩,⟨727,1998,2,d726,d728,d1998⟩,⟨89,2550,1,d88,d90,d2550⟩,⟨41,2688,1,d40,d42,d2688⟩,⟨89,2550,2,d88,d90,d2550⟩,⟨463,2268,1,d462,d464,d2268⟩,⟨1231,270,1,d1230,d1232,d270⟩,⟨3,2730,1,d2,d4,d2730⟩,⟨197,2340,1,d196,d198,d2340⟩] block2712 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2760 : Covered 2760 := advance
  [⟨5,2730,1,d4,d6,d2730⟩,⟨3,2730,1,d2,d4,d2730⟩,⟨7,2730,1,d6,d8,d2730⟩,⟨199,2340,1,d198,d200,d2340⟩,⟨7,2730,2,d6,d8,d2730⟩,⟨5,2730,1,d4,d6,d2730⟩,⟨1289,1452,1,d1288,d1290,d1452⟩,⟨5,2730,2,d4,d6,d2730⟩,⟨811,1932,1,d810,d812,d1932⟩,⟨7,2730,1,d6,d8,d2730⟩,⟨811,1932,2,d810,d812,d1932⟩,⟨29,2688,1,d28,d30,d2688⟩,⟨17,2730,1,d16,d18,d2730⟩,⟨29,2688,2,d28,d30,d2688⟩,⟨19,2730,1,d18,d20,d2730⟩,⟨31,2688,1,d30,d32,d2688⟩,⟨19,2730,2,d18,d20,d2730⟩,⟨1301,150,1,d1300,d1302,d150⟩,⟨881,1872,1,d880,d882,d1872⟩,⟨1301,150,2,d1300,d1302,d150⟩,⟨727,2028,1,d726,d728,d2028⟩,⟨307,2142,1,d306,d308,d2142⟩,⟨2753,4,1,d2752,d2754,d4⟩,⟨1289,180,1,d1288,d1290,d180⟩] block2736 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2784 : Covered 2784 := advance
  [⟨29,2730,1,d28,d30,d2730⟩,⟨1289,180,2,d1288,d1290,d180⟩,⟨31,2730,1,d30,d32,d2730⟩,⟨967,828,1,d966,d968,d828⟩,⟨31,2730,2,d30,d32,d2730⟩,⟨17,2730,1,d16,d18,d2730⟩,⟨2753,12,1,d2752,d2754,d12⟩,⟨17,2730,2,d16,d18,d2730⟩,⟨79,2688,1,d78,d80,d2688⟩,⟨19,2730,1,d18,d20,d2730⟩,⟨79,2688,2,d78,d80,d2688⟩,⟨41,2688,1,d40,d42,d2688⟩,⟨41,2730,1,d40,d42,d2730⟩,⟨41,2688,2,d40,d42,d2688⟩,⟨463,2310,1,d462,d464,d2310⟩,⟨727,1320,1,d726,d728,d1320⟩,⟨463,2310,2,d462,d464,d2310⟩,⟨1289,198,1,d1288,d1290,d198⟩,⟨89,2688,1,d88,d90,d2688⟩,⟨1289,198,2,d1288,d1290,d198⟩,⟨1951,828,1,d1950,d1952,d828⟩,⟨727,1320,3,d726,d728,d1320⟩,⟨1951,828,2,d1950,d1952,d828⟩,⟨881,1020,1,d880,d882,d1020⟩] block2760 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2808 : Covered 2808 := advance
  [⟨1301,1482,1,d1300,d1302,d1482⟩,⟨881,1020,2,d880,d882,d1020⟩,⟨1483,1302,1,d1482,d1484,d1302⟩,⟨379,2028,1,d378,d380,d2028⟩,⟨1483,1302,2,d1482,d1484,d1302⟩,⟨29,2730,1,d28,d30,d2730⟩,⟨197,2592,1,d196,d198,d2592⟩,⟨29,2730,2,d28,d30,d2730⟩,⟨199,2592,1,d198,d200,d2592⟩,⟨31,2730,1,d30,d32,d2730⟩,⟨3,2790,1,d2,d4,d2790⟩,⟨461,1872,1,d460,d462,d1872⟩,⟨5,2790,1,d4,d6,d2790⟩,⟨3,2790,1,d2,d4,d2790⟩,⟨7,2790,1,d6,d8,d2790⟩,⟨463,1872,1,d462,d464,d1872⟩,⟨7,2790,2,d6,d8,d2790⟩,⟨5,2790,1,d4,d6,d2790⟩,⟨461,2340,1,d460,d462,d2340⟩,⟨5,2790,2,d4,d6,d2790⟩,⟨463,2340,1,d462,d464,d2340⟩,⟨7,2790,1,d6,d8,d2790⟩,⟨463,2340,2,d462,d464,d2340⟩,⟨1289,228,1,d1288,d1290,d228⟩] block2784 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2832 : Covered 2832 := advance
  [⟨17,2790,1,d16,d18,d2790⟩,⟨1289,228,2,d1288,d1290,d228⟩,⟨19,2790,1,d18,d20,d2790⟩,⟨271,2268,1,d270,d272,d2268⟩,⟨19,2790,2,d18,d20,d2790⟩,⟨41,2730,1,d40,d42,d2730⟩,⟨701,2112,1,d700,d702,d2112⟩,⟨41,2730,2,d40,d42,d2730⟩,⟨127,2688,1,d126,d128,d2688⟩,⟨967,882,1,d966,d968,d882⟩,⟨127,2688,2,d126,d128,d2688⟩,⟨1289,240,1,d1288,d1290,d240⟩,⟨29,2790,1,d28,d30,d2790⟩,⟨1289,240,2,d1288,d1290,d240⟩,⟨31,2790,1,d30,d32,d2790⟩,⟨1409,4,1,d1408,d1410,d4⟩,⟨31,2790,2,d30,d32,d2790⟩,⟨17,2790,1,d16,d18,d2790⟩,⟨2393,432,1,d2392,d2394,d432⟩,⟨17,2790,2,d16,d18,d2790⟩,⟨1999,828,1,d1998,d2000,d828⟩,⟨19,2790,1,d18,d20,d2790⟩,⟨1999,828,2,d1998,d2000,d828⟩,⟨449,1932,1,d448,d450,d1932⟩] block2808 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2856 : Covered 2856 := advance
  [⟨41,2790,1,d40,d42,d2790⟩,⟨449,1932,2,d448,d450,d1932⟩,⟨1951,882,1,d1950,d1952,d882⟩,⟨19,2790,3,d18,d20,d2790⟩,⟨1951,882,2,d1950,d1952,d882⟩,⟨1409,18,1,d1408,d1410,d18⟩,⟨1217,1620,1,d1216,d1218,d1620⟩,⟨1409,18,2,d1408,d1410,d18⟩,⟨727,2112,1,d726,d728,d2112⟩,⟨991,858,1,d990,d992,d858⟩,⟨727,2112,2,d726,d728,d2112⟩,⟨1301,240,1,d1300,d1302,d240⟩,⟨701,2142,1,d700,d702,d2142⟩,⟨1301,240,2,d1300,d1302,d240⟩,⟨701,2142,2,d700,d702,d2142⟩,⟨79,2688,1,d78,d80,d2688⟩,⟨1951,882,4,d1950,d1952,d882⟩,⟨29,2790,1,d28,d30,d2790⟩,⟨701,2142,3,d700,d702,d2142⟩,⟨29,2790,2,d28,d30,d2790⟩,⟨919,1932,1,d918,d920,d1932⟩,⟨31,2790,1,d30,d32,d2790⟩,⟨919,1932,2,d918,d920,d1932⟩,⟨461,1932,1,d460,d462,d1932⟩] block2832 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2880 : Covered 2880 := advance
  [⟨2393,462,1,d2392,d2394,d462⟩,⟨461,1932,2,d460,d462,d1932⟩,⟨127,2730,1,d126,d128,d2730⟩,⟨463,1932,1,d462,d464,d1932⟩,⟨127,2730,2,d126,d128,d2730⟩,⟨1409,42,1,d1408,d1410,d42⟩,⟨521,2340,1,d520,d522,d2340⟩,⟨1409,42,2,d1408,d1410,d42⟩,⟨271,2592,1,d270,d272,d2592⟩,⟨991,882,1,d990,d992,d882⟩,⟨2861,4,1,d2860,d2862,d4⟩,⟨89,2688,1,d88,d90,d2688⟩,⟨2861,6,1,d2860,d2862,d6⟩,⟨89,2688,2,d88,d90,d2688⟩,⟨79,2790,1,d78,d80,d2790⟩,⟨379,2112,1,d378,d380,d2112⟩,⟨79,2790,2,d78,d80,d2790⟩,⟨41,2790,1,d40,d42,d2790⟩,⟨1721,1152,1,d1720,d1722,d1152⟩,⟨41,2790,2,d40,d42,d2790⟩,⟨1721,1152,2,d1720,d1722,d1152⟩,⟨463,1950,1,d462,d464,d1950⟩,⟨271,2592,4,d270,d272,d2592⟩,⟨929,1020,1,d928,d930,d1020⟩] block2856 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2904 : Covered 2904 := advance
  [⟨89,2790,1,d88,d90,d2790⟩,⟨929,1020,2,d928,d930,d1020⟩,⟨1999,882,1,d1998,d2000,d882⟩,⟨271,2340,1,d270,d272,d2340⟩,⟨1999,882,2,d1998,d2000,d882⟩,⟨701,1482,1,d700,d702,d1482⟩,⟨197,2688,1,d196,d198,d2688⟩,⟨701,1482,2,d700,d702,d1482⟩,⟨199,2688,1,d198,d200,d2688⟩,⟨79,2730,1,d78,d80,d2730⟩,⟨199,2688,2,d198,d200,d2688⟩,⟨701,1488,1,d700,d702,d1488⟩,⟨1409,1482,1,d1408,d1410,d1482⟩,⟨701,1488,2,d700,d702,d1488⟩,⟨1409,1482,2,d1408,d1410,d1482⟩,⟨1231,432,1,d1230,d1232,d432⟩,⟨1999,882,4,d1998,d2000,d882⟩,⟨449,1998,1,d448,d450,d1998⟩,⟨1409,1488,1,d1408,d1410,d1488⟩,⟨449,1998,2,d448,d450,d1998⟩,⟨307,2592,1,d306,d308,d2592⟩,⟨379,2142,1,d378,d380,d2142⟩,⟨307,2592,2,d306,d308,d2592⟩,⟨379,2142,2,d378,d380,d2142⟩] block2880 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2928 : Covered 2928 := advance
  [⟨2441,462,1,d2440,d2442,d462⟩,⟨701,1488,4,d700,d702,d1488⟩,⟨2441,462,2,d2440,d2442,d462⟩,⟨727,1452,1,d726,d728,d1452⟩,⟨2393,4,9,d2392,d2394,d4⟩,⟨89,2730,1,d88,d90,d2730⟩,⟨881,2028,1,d880,d882,d2028⟩,⟨89,2730,2,d88,d90,d2730⟩,⟨1483,1428,1,d1482,d1484,d1428⟩,⟨811,1290,1,d810,d812,d1290⟩,⟨1483,1428,2,d1482,d1484,d1428⟩,⟨521,1872,1,d520,d522,d1872⟩,⟨2393,522,1,d2392,d2394,d522⟩,⟨521,1872,2,d520,d522,d1872⟩,⟨127,2790,1,d126,d128,d2790⟩,⟨811,1290,3,d810,d812,d1290⟩,⟨127,2790,2,d126,d128,d2790⟩,⟨461,1998,1,d460,d462,d1998⟩,⟨1301,1620,1,d1300,d1302,d1620⟩,⟨461,1998,2,d460,d462,d1998⟩,⟨811,2112,1,d810,d812,d2112⟩,⟨307,2310,1,d306,d308,d2310⟩,⟨811,2112,2,d810,d812,d2112⟩,⟨449,2028,1,d448,d450,d2028⟩] block2904 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2952 : Covered 2952 := advance
  [⟨197,2730,1,d196,d198,d2730⟩,⟨449,2028,2,d448,d450,d2028⟩,⟨199,2730,1,d198,d200,d2730⟩,⟨919,1092,1,d918,d920,d1092⟩,⟨199,2730,2,d198,d200,d2730⟩,⟨919,1092,2,d918,d920,d1092⟩,⟨1481,1452,1,d1480,d1482,d1452⟩,⟨461,1998,4,d460,d462,d1998⟩,⟨1483,1452,1,d1482,d1484,d1452⟩,⟨727,1482,1,d726,d728,d1482⟩,⟨1483,1452,2,d1482,d1484,d1452⟩,⟨727,1482,2,d726,d728,d1482⟩,⟨1217,1722,1,d1216,d1218,d1722⟩,⟨449,2028,4,d448,d450,d2028⟩,⟨811,2130,1,d810,d812,d2130⟩,⟨127,2688,1,d126,d128,d2688⟩,⟨811,2130,2,d810,d812,d2130⟩,⟨197,2550,1,d196,d198,d2550⟩,⟨2753,192,1,d2752,d2754,d192⟩,⟨1471,4,1,d1470,d1472,d4⟩,⟨859,2088,1,d858,d860,d2088⟩,⟨79,2790,1,d78,d80,d2790⟩,⟨859,2088,2,d858,d860,d2088⟩,⟨461,2028,1,d460,d462,d2028⟩] block2928 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block2976 : Covered 2976 := advance
  [⟨1721,1230,1,d1720,d1722,d1230⟩,⟨461,2028,2,d460,d462,d2028⟩,⟨811,2142,1,d810,d812,d2142⟩,⟨307,2340,1,d306,d308,d2340⟩,⟨811,2142,2,d810,d812,d2142⟩,⟨1217,522,1,d1216,d1218,d522⟩,⟨929,2028,1,d928,d930,d2028⟩,⟨1217,522,2,d1216,d1218,d522⟩,⟨271,2688,1,d270,d272,d2688⟩,⟨1471,18,1,d1470,d1472,d18⟩,⟨271,2688,2,d270,d272,d2688⟩,⟨1471,18,2,d1470,d1472,d18⟩,⟨1481,1482,1,d1480,d1482,d1482⟩,⟨461,2028,4,d460,d462,d2028⟩,⟨967,1998,1,d966,d968,d1998⟩,⟨967,1032,1,d966,d968,d1032⟩,⟨967,1998,2,d966,d968,d1998⟩,⟨89,2790,1,d88,d90,d2790⟩,⟨701,2268,1,d700,d702,d2268⟩,⟨1483,4,1,d1482,d1484,d4⟩,⟨379,2592,1,d378,d380,d2592⟩,⟨1471,30,1,d1470,d1472,d30⟩,⟨3,2970,1,d2,d4,d2970⟩,⟨521,1932,1,d520,d522,d1932⟩] block2952 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem block3000 : Covered 3000 := advance
  [⟨5,2970,1,d4,d6,d2970⟩,⟨3,2970,1,d2,d4,d2970⟩,⟨7,2970,1,d6,d8,d2970⟩,⟨1483,12,1,d1482,d1484,d12⟩,⟨7,2970,2,d6,d8,d2970⟩,⟨5,2970,1,d4,d6,d2970⟩,⟨1889,1092,1,d1888,d1890,d1092⟩,⟨5,2970,2,d4,d6,d2970⟩,⟨1951,1032,1,d1950,d1952,d1032⟩,⟨7,2970,1,d6,d8,d2970⟩,⟨1951,1032,2,d1950,d1952,d1032⟩,⟨197,2592,1,d196,d198,d2592⟩,⟨17,2970,1,d16,d18,d2970⟩,⟨197,2592,2,d196,d198,d2592⟩,⟨19,2970,1,d18,d20,d2970⟩,⟨199,2592,1,d198,d200,d2592⟩,⟨19,2970,2,d18,d20,d2970⟩,⟨521,1950,1,d520,d522,d1950⟩,⟨881,2112,1,d880,d882,d2112⟩,⟨521,1950,2,d520,d522,d1950⟩,⟨307,2688,1,d306,d308,d2688⟩,⟨1483,30,1,d1482,d1484,d30⟩,⟨307,2688,2,d306,d308,d2688⟩,⟨1289,420,1,d1288,d1290,d420⟩] block2976 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out1 : noCandidate 1 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out2 : noCandidate 2 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out3 : noCandidate 3 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out4 : noCandidate 4 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out5 : noCandidate 5 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out6 : noCandidate 6 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out7 : noCandidate 7 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out8 : noCandidate 8 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out10 : noCandidate 10 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out520 : noCandidate 520 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out689 : noCandidate 689 = true := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem out740 : noCandidate 740 = true := by decide

theorem negative {n : ℕ} (h : 0 < a n) (hex : n ∈ exceptions) : False := by
  obtain ⟨⟨p,q,k⟩,hw⟩ := (Set.ncard_pos (finite_tuples n)).mp h
  apply excluded hex hw
  simp only [exceptions,Finset.mem_insert,Finset.mem_singleton] at hex
  rcases hex with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact out1
  · exact out2
  · exact out3
  · exact out4
  · exact out5
  · exact out6
  · exact out7
  · exact out8
  · exact out10
  · exact out520
  · exact out689
  · exact out740

end DivisorSums

theorem OMA.solution : OMA.R_oeis_a210722_R1.H1 := fun n hn hb => ⟨DivisorSums.negative, DivisorSums.block3000 n hn hb⟩
