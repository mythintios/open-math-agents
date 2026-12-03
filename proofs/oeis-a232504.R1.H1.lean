import OMAReductions.R_oeis_a232504_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

namespace PartitionCounts

open Finset Nat.Partition

def allowed (a : ℕ → Bool) (k : ℕ) {n : ℕ} (p : Nat.Partition n) : Prop :=
  ∀ j ∈ p.parts, j ≤ k ∧ a j = true

noncomputable def eligible (a : ℕ → Bool) (k n : ℕ) : Finset (Nat.Partition n) := by
  classical exact univ.filter (allowed a k)

theorem mem_eligible {a : ℕ → Bool} {k n : ℕ} {p : Nat.Partition n} :
    p ∈ eligible a k n ↔ allowed a k p := by classical simp [eligible]

noncomputable def count (a : ℕ → Bool) (k n : ℕ) := (eligible a k n).card

theorem absent (a : ℕ → Bool) (k n : ℕ) :
    (eligible a (k+1) n).filter (fun p => k+1 ∉ p.parts) = eligible a k n := by
  classical
  ext p
  simp only [mem_filter,mem_eligible]
  constructor
  · intro ⟨hp,hn⟩ j hj
    obtain ⟨hb,ha⟩ := hp j hj
    exact ⟨by by_contra! h; exact hn ((by omega : j = k+1) ▸ hj),ha⟩
  · intro hp
    exact ⟨fun j hj => ⟨(hp j hj).1.trans (by omega),(hp j hj).2⟩,
      fun hj => by have := (hp (k+1) hj).1; omega⟩

theorem present (a : ℕ → Bool) (k n : ℕ) (hn : k+1 ≤ n) (ha : a (k+1) = true) :
    ((eligible a (k+1) n).filter (fun p => k+1 ∈ p.parts)).card = count a (k+1) (n-(k+1)) := by
  classical
  let e := partitionWithPartEquiv (by omega : 1 ≤ k+1) hn
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap : (eligible a (k+1) (n-(k+1))).map f =
      (eligible a (k+1) n).filter (fun p => k+1 ∈ p.parts) := by
    ext p
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := mem_map.mp h
      refine mem_filter.mpr ⟨mem_eligible.mpr ?_,(e.symm q).property⟩
      intro j hj
      change j ∈ (e.symm q).val.parts at hj
      rw [partitionWithPartEquiv_symm_apply_parts] at hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · exact ⟨le_rfl,ha⟩
      · exact mem_eligible.mp hq j hj
    · intro h
      obtain ⟨hp,hm⟩ := mem_filter.mp h
      let pp : {p : Nat.Partition n // k+1 ∈ p.parts} := ⟨p,hm⟩
      refine mem_map.mpr ⟨e pp,mem_eligible.mpr ?_,congrArg Subtype.val (e.symm_apply_apply pp)⟩
      intro j hj
      change j ∈ (e pp).parts at hj
      rw [partitionWithPartEquiv_apply_parts] at hj
      exact mem_eligible.mp hp j (Multiset.mem_of_le (Multiset.erase_le _ _) hj)
  rw [← hmap,card_map]
  rfl

theorem recurrence (a : ℕ → Bool) (k n : ℕ) :
    count a (k+1) n = count a k n +
      (if k+1 ≤ n ∧ a (k+1) = true then count a (k+1) (n-(k+1)) else 0) := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := eligible a (k+1) n) (fun p => k+1 ∈ p.parts)
  rw [absent] at h
  by_cases hx : k+1 ≤ n ∧ a (k+1) = true
  · rw [if_pos hx,present a k n hx.1 hx.2] at *
    unfold count at *
    omega
  · rw [if_neg hx,add_zero]
    have he : (eligible a (k+1) n).filter (fun p => k+1 ∈ p.parts) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hp,hm⟩ := mem_filter.mp hp
      exact hx ⟨le_of_mem_parts hm,(mem_eligible.mp hp _ hm).2⟩
    rw [he,card_empty,zero_add] at h
    exact h.symm

theorem count_zero (a : ℕ → Bool) (n : ℕ) : count a 0 n = if n=0 then 1 else 0 := by
  classical
  by_cases he : n=0
  · subst n
    have h : ∀ p : Nat.Partition 0, allowed a 0 p := by
      intro p j hj
      simp at hj
    simp [count,eligible,h]
  · rw [if_neg he,count,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hparts : p.parts = 0 := Multiset.eq_zero_of_forall_notMem (fun j hj => by
      have h := (mem_eligible.mp hp j hj).1
      have hj' := p.parts_pos hj
      omega)
    exact he (by simpa [hparts] using p.parts_sum.symm)

theorem count_all (n K : ℕ) (hk : n ≤ K) :
    count (fun _ => true) K n = Fintype.card (Nat.Partition n) := by
  classical
  have he : eligible (fun _ => true) K n = univ := by
    ext p
    simp only [mem_eligible,mem_univ,iff_true]
    exact fun j hj => ⟨(le_of_mem_parts hj).trans hk,rfl⟩
  simp [count,he]

theorem count_distinct (n K : ℕ) (hk : n ≤ K) :
    count (fun d => decide (¬ Even d)) K n = (distincts n).card := by
  classical
  rw [← card_odds_eq_card_distincts]
  apply congrArg Finset.card
  ext p
  simp only [mem_eligible,odds,restricted,mem_filter,mem_univ,true_and]
  constructor
  · exact fun h j hj => of_decide_eq_true (h j hj).2
  · exact fun h j hj => ⟨(le_of_mem_parts hj).trans hk,decide_eq_true (h j hj)⟩



def value (x : Array ℕ) (i : ℕ) := (x[i]?).getD 0



def pack (B : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pack B f n + B^n * f n

theorem pack_formula (a : ℕ → Bool) (k B N : ℕ) (ha : a (k+1) = true) :
    pack B (count a (k+1)) N = pack B (count a k) N +
      B^(k+1) * pack B (count a (k+1)) (N-(k+1)) := by
  induction N with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,ih,recurrence a k n]
    by_cases h : k+1 ≤ n
    · have hsub : n+1-(k+1) = (n-(k+1))+1 := by omega
      rw [if_pos ⟨h,ha⟩,hsub,pack]
      have he : B^n = B^(k+1) * B^(n-(k+1)) := by rw [← pow_add]; congr 1; omega
      rw [he]
      ring
    · have h₁ : n-(k+1) = 0 := by omega
      have h₂ : n+1-(k+1) = 0 := by omega
      simp [h,h₁,h₂,pack]

theorem pack_tail (B : ℕ) (f : ℕ → ℕ) (m t : ℕ) :
    ∃ z, pack B f (m+t) = pack B f m + B^m*z := by
  induction t with
  | zero => exact ⟨0,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨z+B^t*f (m+t),by rw [Nat.add_succ,pack,hz,pow_add]; ring⟩

theorem pack_base (a : ℕ → Bool) (B n : ℕ) : pack B (count a 0) (n+1) = 1 := by
  induction n with
  | zero => simp [pack,count_zero]
  | succ n ih => rw [pack,ih,count_zero]; simp

def factors (a : ℕ → Bool) (B N : ℕ) : ℕ → ZMod (B^N)
  | 0 => 1
  | k+1 => factors a B N k * (if a (k+1) then 1-(B : ZMod (B^N))^(k+1) else 1)

theorem inverse_pack (a : ℕ → Bool) (B N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k ≤ N) :
    (pack B (count a k) N : ZMod (B^N)) * factors a B N k = 1 := by
  induction k with
  | zero =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp [factors,pack_base]
  | succ k ih =>
    specialize ih (by omega)
    rw [factors]
    by_cases ha : a (k+1) = true
    · rw [if_pos ha]
      have hrel := congrArg (fun z : ℕ => (z : ZMod (B^N))) (pack_formula a k B N ha)
      push_cast at hrel
      obtain ⟨z,hz⟩ := pack_tail B (count a (k+1)) (N-(k+1)) (k+1)
      have hadd : N-(k+1)+(k+1) = N := by omega
      rw [hadd] at hz
      have ht := congrArg (fun z : ℕ => (z : ZMod (B^N))) hz
      push_cast at ht
      have hnil : (B : ZMod (B^N))^(k+1) * (B : ZMod (B^N))^(N-(k+1)) = 0 := by
        rw [← pow_add,show k+1+(N-(k+1))=N by omega,← Nat.cast_pow,ZMod.natCast_self]
      have hstep : (pack B (count a (k+1)) N : ZMod (B^N)) * (1-(B : ZMod (B^N))^(k+1)) =
          pack B (count a k) N := by
        linear_combination hrel - (B : ZMod (B^N))^(k+1)*ht - (z : ZMod (B^N))*hnil
      rw [mul_comm (factors a B N k) _,← mul_assoc,hstep,ih]
    · have he : count a (k+1) = count a k := by
        funext i; rw [recurrence]; simp [ha]
      simp [ha,he,ih]

def cancelFactors (a : ℕ → Bool) (B M start : ℕ) : ℕ → ℕ
  | 0 => start
  | k+1 =>
    let u := cancelFactors a B M start k
    if a (k+1) then (u * (M+1-B^(k+1))) % M else u

theorem cancel_cast (a : ℕ → Bool) (B N start k : ℕ) (hB : 0 < B) (hk : k ≤ N) :
    (cancelFactors a B (B^N) start k : ZMod (B^N)) =
      (start : ZMod (B^N))*factors a B N k := by
  induction k with
  | zero => simp [cancelFactors,factors]
  | succ k ih =>
    specialize ih (by omega)
    have hle : B^(k+1) ≤ B^N := Nat.pow_le_pow_right hB hk
    by_cases ha : a (k+1) = true
    · simp [cancelFactors,factors,ha,ZMod.natCast_mod,Nat.cast_sub (show B^(k+1) ≤ B^N+1 by omega),
        Nat.cast_add,Nat.cast_one,Nat.cast_pow,ih,mul_assoc]
    · simp [cancelFactors,factors,ha,ih]

theorem pack_lt (B : ℕ) (_hB : 0<B) (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i<n,f i<B) :
    pack B f n < B^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    specialize ih (fun i hi => hf i (by omega))
    have hle := Nat.mul_le_mul_left (B^n) (hf n (by omega))
    rw [pack,pow_succ]
    nlinarith only [hle,ih]

theorem pack_unique (B : ℕ) (hB : 0 < B) (f g : ℕ → ℕ) (n : ℕ) (hf : ∀ i<n,f i<B)
    (hg : ∀ i<n,g i<B) (he : pack B f n = pack B g n) : ∀ i<n, f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hf' := fun i (h : i<n) => hf i (by omega)
    have hg' := fun i (h : i<n) => hg i (by omega)
    have he' := congrArg (· % B^n) he
    simp only [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (pack_lt B hB f n hf'),
      Nat.mod_eq_of_lt (pack_lt B hB g n hg')] at he'
    intro i hi
    by_cases h : i=n
    · subst i; rw [pack,pack,he'] at he
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hB _) (Nat.add_left_cancel he)
    · exact ih hf' hg' he' _ (by omega)

theorem decode (a : ℕ → Bool) {K N w : ℕ} (hN : 0<N) (hk : K≤N) (hw : N≤w)
    (row : Array ℕ) (hb : ∀ i<N, value row i < 2^w)
    (hc : cancelFactors a (2^w) ((2^w)^N) (pack (2^w) (value row) N) K = 1) :
    ∀ i<N, value row i = count a K i := by
  let B := 2^w
  have hB : 0 < B := by dsimp [B]; positivity
  have hh (i : ℕ) (hi : i<N) : count a K i < B := by
    calc
      _ ≤ Fintype.card (Nat.Partition i) := Finset.card_le_univ _
      _ ≤ Fintype.card (Composition i) := Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj (n := i))
      _ = 2^(i-1) := composition_card i
      _ < B := Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have actual := inverse_pack a B N hN K hk
  have cand : (pack B (value row) N : ZMod (B^N)) * factors a B N K = 1 := by
    rw [← cancel_cast a B N _ K hB hk,show cancelFactors a B (B^N) (pack B (value row) N) K = 1 from hc,Nat.cast_one]
  have he : (pack B (value row) N : ZMod (B^N)) = (pack B (count a K) N : ZMod (B^N)) := by
    calc
      _ = (pack B (value row) N : ZMod (B^N)) * ((pack B (count a K) N : ZMod (B^N))*factors a B N K) := by rw [actual,mul_one]
      _ = (pack B (count a K) N : ZMod (B^N)) * ((pack B (value row) N : ZMod (B^N))*factors a B N K) := by ring
      _ = _ := by rw [cand,mul_one]
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  change _ % _ = _ % _ at hm
  rw [Nat.mod_eq_of_lt (pack_lt _ hB _ _ hb),Nat.mod_eq_of_lt (pack_lt _ hB _ _ hh)] at hm
  exact pack_unique B hB _ _ N hb hh hm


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




def modPower (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel+1, a, e =>
      if e = 0 then 1 else
      let t := modPower p fuel (a*a % p) (e/2)
      if e % 2 = 0 then t else t*a % p

theorem modPower_cast (p fuel a e : ℕ) (h : e < 2^fuel) :
    (modPower p fuel a e : ZMod p) = (a : ZMod p)^e := by
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [modPower,this]
  | succ k ih =>
    rw [pow_succ] at h
    have hj : e/2 < 2^k := by omega
    by_cases hz : e = 0
    · simp [modPower,hz]
    rw [modPower,if_neg hz]
    by_cases he : e % 2 = 0
    · rw [if_pos he,ih _ _ hj,ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul]
      congr 1
      omega
    · rw [if_neg he,ZMod.natCast_mod,Nat.cast_mul,ih _ _ hj,ZMod.natCast_mod,Nat.cast_mul,
          ← sq,← pow_mul,← pow_succ]
      congr 1
      omega

def onePower (p a e : ℕ) := modPower p 96 a e % p == 1 % p

theorem onePower_iff (p a e : ℕ) (h : e < 2^96) :
    onePower p a e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← modPower_cast p 96 a e h]
  simpa [onePower] using (ZMod.natCast_eq_natCast_iff' (modPower p 96 a e) 1 p).symm

def AllPrime : List ℕ → Prop
  | [] => True
  | h::t => h.Prime ∧ AllPrime t

theorem prime_mem {l : List ℕ} (h : AllPrime l) {q : ℕ} (hq : q ∈ l) : q.Prime := by
  induction l with
  | nil => simp at hq
  | cons a t ih =>
    rcases List.mem_cons.mp hq with rfl | he
    · exact h.1
    · exact ih h.2 he

theorem certifyPrime {p : ℕ} (a : ℕ) (f : List ℕ) (hf : AllPrime f)
    (valid : f.prod = p-1 ∧ p < 2^96 ∧ onePower p a (p-1) = true ∧
      f.eraseDups.all (fun d => !onePower p a ((p-1)/d)) = true := by decide) : p.Prime := by
  obtain ⟨hh,hb,h1,hn⟩ := valid
  apply lucas_primality p (a : ZMod p) ((onePower_iff _ _ _ (by omega)).mp h1)
  intro q hq hqd he
  rw [← hh] at hqd
  have hm := mem_list_primes_of_dvd_prod hq.prime (fun s hs => (prime_mem hf hs).prime) hqd
  have hx := List.all_eq_true.mp hn q (List.mem_eraseDups.mpr hm)
  have hdiv := Nat.div_le_self (p-1) q
  have ht := (onePower_iff p a ((p-1)/q) (by omega)).mpr he
  simp [ht] at hx





def PrimeStack (s : List ℕ) := ∀ p ∈ s, Nat.Prime p

theorem allPrime_of_stack {s : List ℕ} (h : PrimeStack s) : AllPrime s := by
  induction s with
  | nil => trivial
  | cons p t ih =>
    exact ⟨h p (by simp),ih (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

def validFactors (p g : ℕ) (fs : List ℕ) : Bool :=
  decide (fs.prod = p-1 ∧ p < 2^96) && onePower p g (p-1) &&
    fs.eraseDups.all (fun d => !onePower p g ((p-1)/d))

theorem validFactors_prime {p g : ℕ} {fs : List ℕ} (hf : PrimeStack fs)
    (hv : validFactors p g fs = true) : p.Prime := by
  simp only [validFactors,Bool.and_eq_true,decide_eq_true_eq] at hv
  exact certifyPrime g fs (allPrime_of_stack hf) ⟨hv.1.1.1,hv.1.1.2,hv.1.2,hv.2⟩

def readOps : List ℕ → List (ℕ × ℕ)
  | [] => []
  | tag::rest =>
    if tag%2 = 0 then (tag,tag/2)::readOps rest
    else match rest with
      | [] => []
      | p::ops => (tag,p)::readOps ops

def step (s : List ℕ) (op : ℕ × ℕ) : List ℕ :=
  if op.1%2 = 0 then
    if testPrime op.2 then op.2::s else []
  else
    let k := (op.1/2)%128
    if validFactors op.2 (op.1/256) (s.take k) then op.2::s.drop k else []

theorem step_sound (s : List ℕ) (op : ℕ × ℕ) (hs : PrimeStack s) : PrimeStack (step s op) := by
  unfold step
  split
  · split
    · rename_i h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (testPrime_correct _).mp h
      · exact hs q hq
    · simp [PrimeStack]
  · dsimp only
    split
    · rename_i h
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact validFactors_prime (fun d hd => hs d (List.mem_of_mem_take hd)) h
      · exact hs q (List.mem_of_mem_drop hq)
    · simp [PrimeStack]

theorem run_sound (ops : List (ℕ × ℕ)) (s : List ℕ) (hs : PrimeStack s) :
    PrimeStack (ops.foldl step s) := by
  induction ops generalizing s with
  | nil => exact hs
  | cons op ops ih => exact ih _ (step_sound s op hs)

def primeCode (p : ℕ) (code : List ℕ) : Bool :=
  (readOps code).foldl step [] == [p]

theorem primeCode_sound {p : ℕ} {code : List ℕ} (h : primeCode p code = true) : p.Prime := by
  have he : (readOps code).foldl step [] = [p] := beq_iff_eq.mp h
  have hs := run_sound (readOps code) [] (by simp [PrimeStack])
  rw [he] at hs
  exact hs p (by simp)




set_option maxRecDepth 8192 in
def ordinaryData : Array ℕ := #[1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176,231,297,385,490,627,792,1002,1255,1575,1958,2436,3010,3718,4565,5604,6842,8349,10143,12310,14883,17977,21637,26015,31185,37338,44583,53174,63261,75175,89134,105558,124754,147273,173525,204226,239943,281589,329931,386155,451276,526823,614154,715220,831820,966467,1121505,1300156,1505499,1741630,2012558,2323520,2679689,3087735,3554345,4087968,4697205,5392783,6185689,7089500,8118264,9289091,10619863,12132164,13848650,15796476,18004327,20506255,23338469,26543660,30167357,34262962,38887673,44108109,49995925,56634173,64112359,72533807,82010177,92669720,104651419,118114304,133230930,150198136,169229875,190569292,214481126,241265379,271248950,304801365,342325709,384276336,431149389,483502844,541946240,607163746,679903203,761002156,851376628,952050665,1064144451,1188908248,1327710076,1482074143,1653668665,1844349560,2056148051,2291320912,2552338241,2841940500,3163127352,3519222692,3913864295,4351078600,4835271870,5371315400,5964539504,6620830889,7346629512,8149040695,9035836076,10015581680,11097645016,12292341831,13610949895,15065878135,16670689208,18440293320,20390982757,22540654445,24908858009,27517052599,30388671978,33549419497,37027355200,40853235313,45060624582,49686288421,54770336324,60356673280,66493182097,73232243759,80630964769,88751778802,97662728555,107438159466,118159068427,129913904637,142798995930,156919475295,172389800255,189334822579,207890420102,228204732751,250438925115,274768617130,301384802048,330495499613,362326859895,397125074750,435157697830,476715857290,522115831195,571701605655,625846753120,684957390936,749474411781,819876908323,896684817527,980462880430,1071823774337,1171432692373,1280011042268,1398341745571,1527273599625,1667727404093,1820701100652,1987276856363,2168627105469,2366022741845,2580840212973,2814570987591,3068829878530,3345365983698,3646072432125,3972999029388,4328363658647,4714566886083,5134205287973,5590088317495,6085253859260,6622987708040,7206841706490,7840656226137,8528581302375,9275102575355,10085065885767,10963707205259,11916681236278,12950095925895]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinaryBound : ∀ i : Fin 215, value ordinaryData i < 2^215 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem ordinaryProduct : cancelFactors (fun _ => true) (2^215) ((2^215)^215)
    (pack (2^215) (value ordinaryData) 215) 214 = 1 := by decide

theorem ordinaryChecked : ∀ i < 215, value ordinaryData i = count (fun _ => true) 214 i :=
  decode (fun _ => true) (by decide) (by decide) (by decide) ordinaryData
    (fun i h => ordinaryBound ⟨i,h⟩) ordinaryProduct

set_option maxRecDepth 8192 in
def oddData : Array ℕ := #[1,1,1,2,2,3,4,5,6,8,10,12,15,18,22,27,32,38,46,54,64,76,89,104,122,142,165,192,222,256,296,340,390,448,512,585,668,760,864,982,1113,1260,1426,1610,1816,2048,2304,2590,2910,3264,3658,4097,4582,5120,5718,6378,7108,7917,8808,9792,10880,12076,13394,14848,16444,18200,20132,22250,24576,27130,29927,32992,36352,40026,44046,48446,53250,58499,64234,70488,77312,84756,92864,101698,111322,121792,133184,145578,159046,173682,189586,206848,225585,245920,267968,291874,317788,345856,376256,409174,444793,483330,525016,570078,618784,671418,728260,789640,855906,927406,1004544,1087744,1177438,1274118,1378304,1490528,1611388,1741521,1881578,2032290,2194432,2368800,2556284,2757826,2974400,3207086,3457027,3725410,4013544,4322816,4654670,5010688,5392550,5802008,6240974,6711480,7215644,7755776,8334326,8953856,9617150,10327156,11086968,11899934,12769602,13699699,14694244,15757502,16893952,18108418,19406016,20792120,22272512,23853318,25540982,27342421,29264960,31316314,33504746,35839008,38328320,40982540,43812110,46828032,50042056,53466624,57114844,61000704,65139008,69545358,74236384,79229676,84543782,90198446,96214550,102614114,109420549,116658616,124354422,132535702,141231780,150473568,160293888,170727424,181810744,193582642,206084096,219358315,233451098,248410816,264288462,281138048,299016608,317984256,338104630,359444904,382075868,406072422,431513602,458482688,487067746,517361670,549462336,583473184,619503296,657667584,698087424,740890786,786212446,834194700,884987529,938748852,995645336,1055852590,1119555488,1186949056,1258238720,1333640710,1413383026,1497705768,1586861606,1681116852,1780751883,1886061684,1997357056,2114965120,2239229960,2370513986,2509198528,2655684608,2810394454,2973772212,3146284870,3328423936,3520706304,3723675326,3937902688,4163989458,4402567324,4654300706,4919887992,5200062976,5495597248,5807301632,6136027874,6482671322,6848172604,7233519619,7639750522,8067955712,8519280128,8994926602,9496158208,10024300890,10580747264,11166959338,11784471548,12434895064,13119920928,13841323582,14600965705,15400801856,16242882560,17129359744,18062490974,19044644146,20078303620,21166075136,22310691192,23515017984,24782061070,26114971540,27517053882,28991772486,30542758738,32173819904,33888946600,35692320960,37588326642,39581557440,41676826624,43879178240,46193897032,48626519094,51182844672,53868949522,56691197084,59656252987,62771098024,66043042088,69479740554,73089209120,76879839744,80860419136,85040145750,89428647940,94036004868,98872765938,103949971456,109279176298,114872472064,120742510607,126902530816,133366383848,140148559930,147264218618,154729217536,162560142890,170774343642,179389964242,188425979304,197902232212,207839472390,218259394656,229184682870,240639052286,252647294208,265235325352,278430235904,292260340224,306755232574,321945841664,337864488192,354544947722,372022512608,390334057172,409518108690,429614917632,450666531450,472716874732,495811828759,519999315040,545329385792,571854313990,599628687918,628709513216,659156314788,691031243770,724399192576,759327910200,795888123110,834153664940,874201606890,916112394270,959969992704,1005862035461,1053879977632,1104119260918,1156679479970,1211664556454,1269182924648,1329347719190,1392276971520,1458093818816,1526926715868,1598909656578,1674182409148,1752890755072,1835186738752,1921228932216,2011182704478,2105220502772,2203522150410,2306275150210,2413675001278,2525925533946,2643239251488,2765837686784,2893951778822,3027822257408,3167700044480,3313846677248,3466534741118,3626048321048,3792683476992,3966748730794,4148565573659,4338469000206,4536808055808,4743946406976,4960262940968,5186152380864,5422025926436,5668311927092,5925456572864,6193924614094,6474200116480,6766787237064,7072211032064,7391018303854,7723778471936,8071084479444,8433553742947,8811829129614,9206579974150,9618503143424,10048324132444,10496798204736,10964711585280,11452882689344,11962163400706,12493440408000,13047636581998,13625712407808,14228667481438,14857542052794,15513418629884,16197423654282,16910729229128,17654554915430,18430169607104,19238893465516,20082099930208,20961217816576,21877733480960,22833193070488,23829204869148,24867441720078,25949643542056,27077619952640,28253252977152,29478499862528,30755396009352,32086058000384,33472686745954,34917570760097,36423089545254,37991717107136,39626025614146,41328689179000,43102487785006,44950311372460,46875164062334,48880168540672,50968570620480,53143743957460,55409194944512,57768567802880,60225649845546,62784376939520,65448839185792,68223286792200,71112136167457,74119976256080,77251575089318,80511886581728,83906057594564,87439435240798,91117574462854,94946245905984,98931444061528,103079395713070,107396568710144,111889681043072,116565710254336,121431903212544,126495786222432,131765175508648,137248188100782,142953253093376,148889123320640,155064887475476,161489982646592,168174207315550,175127734845952,182361127438194,189885350594524,197711788129024,205852257695744,214319026883034,223124829910884,232282884904960,241806911798586,251711150901902,262010382112696,272719944823232,283855758565430,295434344369603,307472846894368,319989057373738,333001437357056,346529143303468,360592052080640,375210787343946,390406746862530,406202130845496,422619971245764,439684162112802,457419491051264,475851671764998,495007377762304,514914277284172,535601069436938,557097521610170,579434508247040,602644050950309,626759360010788,651814877431176,677846321430326,704890732521792,732986521245024,762173517537344,792493021847638,823987858076150,856702428332358,890682769618944,925976612533600,962633441984512,1000704560035328,1040243150979584,1081304348644370,1123945306048160,1168225267521350,1214205643293832,1261950086684682,1311524574011392,1362997487228740,1416439699443142,1471924663429482,1529528503167446,1589330108554312,1651411233432320,1715856596955136,1782753988462274,1852194376012286,1924272018606886,1999084582288680,2076733260276736,2157322897180672,2240962117491470,2327763458527114,2417843507884236,2511323045610351,2608327191289920,2708985556107624,2813432400120490,2921806794949600,3034252791967794,3150919596233664,3271961746402048,3397539300701248,3527818029248524,3662969612954798,3803171849124234,3948608864043776,4099471332835560,4255956706695932,4418269447841280,4586621272457656,4761231401798354,4942326821776384,5130142551375961,5324921920049402,5526916854475456,5736388175033294,5953605902182496,6178849573157632,6412408569364172,6654582454692416,6905681325194186,7166026170543674,7435949247529300,7715794466060288,8005917788147074,8306687640136410,8618485338726400,8941705531262976,9276756650635608,9624061385342750,9984057165275480,10357196663576906,10743948315198452,11144796852752066,11560243860059904,11990808344078336,12437027325849664,12899456450932840,13378670620050080,13875264640662318,14389853899979968,14923075060210662,15475586776823052,16048070440393280,16641230942906536,17255797469365504,17892524315337728,18552191731392520,19235606795358220,19943604313103648,20677047748880384,21436830186242063,22223875320324628,23039138482617536,23883607699335168,24758304784261244,25664286467296970,26602645559925188,27574512158560256,28581054887124232,29623482180174912,30703043607660730,31821031242764410,32978781074283858,34177674464740864,35419139655812608,36704653322667584,38035742178524764,39413984631175424,40841012493194682,42318512747302912,43848229368772905,45431965206770144,47071583926240448,48769012012411666,50526240839972434,52345328808710100,54228403547862276,56177664191435968,58195383726460416,60283911416633536,62445675303823360,64683184789593504,66999033299436018,69395901032399360,71876557798503424,74443865946867656,77100783387488398,79850366709300780,82695774397715674,85640270154839880,88687226325279894,91840127431009792,95102573818807520,98478285423449690,101971105650462730,105585005382256254,109324087111147520,113192589203419858,117194890298591726,121335513847754770,125619132795498490,130050574409982720,134634825265397248,139377036381734912,144282528526859520,149356797685522944,154605520700705120,160034561092715412,165649975061163336,171458017675660736,177465149261191114,183678041983751325,190103586642659098,196748899676004248,203621330385392608,210728468386953976,218078151295684608,225678472649866304,233537790083162880,241664733752111550,250068215026397200,258757435450198016,267741895983024278,277031406528143070,286636095757627718,296566421243219584,306833179901865984,317447518765789464,328420946087110306,339765342786728358,351492974258206912,363616502537591540,376148998849787577,389103956543205484,402495304424600520,416337420505729280,430645146174587072,445433800804233382,460719196811917166,476517655182415360,492846021469767168,509721682291305440,527162582329148598,545187241854615562,563814774790762406,583064907329563392,602957997120594432,623515053047830240,644757755612557334,666708477940781056,689390307433275250,712827068077888960,737043343444141824,762064500379931334,787916713431721746,814626990010044184,842223196321956864,870734084093744242,900189318107640608,930619504576216576,962056220379782044,994532043192721630,1028080582524565920,1062736511703408640,1098535600829904960,1135514750730008498,1173712027936514172,1213166700730163200,1253919276271030014,1296011538852931584,1339486589314355090,1384388885639414580,1430764284784482304,1478660085766970048,1528125074052808586,1579209567281427499,1631965462367952768,1686446284022472878,1742707234728607232,1800805246224619946,1860799032530519872,1922749144567113036,1986718026414081536,2052770073254433792,2120971691055349926,2191391358036657966,2264099687978533120,2339169495422851818,2416675862823958500,2496696209705056142,2579310363879439352,2664600634797244428,2752651889078946330,2843551628300021780,2937390069092795784,3034260225632153600,3134257994575189124,3237482242526609435,3344034896102501494,3454021034668672126,3567548985831680614,3684730423761609196,3805680470429448896,3930517799844061184,4059364745374757400,4192347410249609126,4329595781321881860,4471243846198231222,4617429713826630848,4768295738644494630,4923988648388880384,5084659675675275560,5250464693454186558,5421564354456374560,5598124234742500050,5780314981475902398,5968312465039083520,6162297935619707410,6362458184395157504,6568985709446779998,6782078886540527872,7001942144914244608,7228786148214174518,7462827980729244054,7704291339075503680,7953406729485749760,8210411670865707652,8475550903782345984,8749076605552831010,9031248611609428978,9322334643320220726,9622610542448775692,9932360512443196568,10251877366749901978,10581462784351175488,10921427572733267968,11272091938497237400,11633785765828776960,12006848903051575296,12391631457494629928,12788494098908438540,13197808371673868288,13619957016053893959,14055334298743378466,14504346352981572616,14967411528498953760,15444960751575533888,15937437895497941056,16445300161710121118,16969018471958594188,17509077871744090112,18065977945399587372,18640233243121488514,19232373720292328568,19842945189442326528,20472509785204469270,21121646442630320388,21790951389243426816,22481038651215306112,23192540574062407000,23926108358272941056,24682412610281394566,25462143909222909774,26266013389911124610,27094753342492844032,27949117829248335651,28829883319018418200,29737849339750236888,30673839149670160384,31638700427605669254,32633305982989846610,33658554486099838720,34715371219095227290,35804708848435100160,36927548219271677272,38084899172434148232,39277801384630429508,40507325232515026318,41774572681288312388,43080678198507903008,44426809693814783642,45814169485295430240,47243995293217932480,48717561261903748022,50236179010516854718,51801198713570368742,53414010211976077760,55076044155484162048,56788773177380333568,58553713102334907284,60372424188321958720,62246512403548480780,64177630739362781184,66167480560136966222,68217812991142070080,70330430345465913382,72507187591051510980,74749993858959671642,77060813993993324886,79441670148851154112,81894643423006213370,84421875547541659360,87025570617208259448,89707996870998899650,92471488522574534656,95318447641911228416,98251346089571174528,101272727505042773236,104385209350632943302,107591485012430987264,110894325959908708352,114296583965762716160,117801193387644125199,121411173513469673536,125129630972052918072,128959762210836804066,132904856042561450240,136968296262749272064,141153564339935858166,145464242180631569964,149904014971051051906,154476674097698088756,159186120148954115072,164036365999875151520,169031539982456470528,174175889143689803072,179473782593798967772,184929714947098946238,190548309857993940320,196334323654695984198,202292649073309805056,208428319095005537792,214746510889072288890,221252549864715044864,227951913834539154112,234850237292743767414,241953315811120943689,249267110556045123600,256797752929721054144,264551549339039858718,272534986095487680226,280754734449641432204,289217655763874584718,297930806826997905474,306901445314657443886,316137035399407747392,325645253514488126844,335433994275434973760,345511376563766727650,355885749777096359936,366565700250139849984,377560057851201255424,388877902758842327112,400528572423567315090,412521668719474946048,424867065290966672074,437574915099732795392,450655658177369330930,464120029589126114344,477979067614429745662,492244122149966911170,506926863341272619400,522039290448922361710,537593740955580698210,553602899920329986496,570079809586869714240,587037879252342841892,604490895403729929376,622453032128931789312,640938861809840788774,659963366104899437838,679541947228839136972,699690439537485806528,720425121425732873728,741762727546991701362,763720461362638982518,786316008030210794556,809567547639319166144,833493768804493257344,858113882624395098112,883447637017103810560,909515331441406613044,936337832014301763250,963936587035181776118,992333642927429160960,1021551660608444235569,1051613932299408446200,1082544398786371565568,1114367667144560473278,1147109028938113381600,1180794478907750962944,1215450734159228878080,1251105253865746348958,1287786259497817415734,1325522755594470078524,1364344551089994484950,1404282281210819616484,1445367429957483933184,1487632353187049193472,1531110302311693280552,1575835448629633392352,1621842908304944646196,1669168768013256249344,1717850111270754672832,1767925045464369189888,1819432729601465049152,1872413402797851023360,1926908413523388672000,1982960249624975888832,2040612569147195553350,2099910231971438004433,2160899332294829327200,2223627231970855235620,2288142594734128375808,2354495421332311095576,2422737085588806034050,2492920371420428137984,2565099510834879982920,2639330222933498316202,2715669753945387483554,2794176918319711061374,2874912140903608250624,2957937500233899330304,3043316772971451122764,3131115479507821559040,3221400930774553942016,3314242276286253036964,3409710553449380120290,3507878738169513461128,3608821796790641279424,3712616739400920349720,3819342674540204977856,3929080865345535132928,4041914787171704356882,4157930186724966539284,4277215142748892965176,4399860128302393541590,4525958074670926499072,4655604436952946600398,4788897261364720340170,4925937254307724324352,5066827853243947716352,5211675299425579704384,5360588712526733770910,5513680167226050146304,5671064771790265593856,5832860748710099869700,5999189517441089061374,6170175779303338018816,6345947604595520352920,6526636521979833420402,6712377610196059013120,6903309592164339957404,7099574931537767204250]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem oddBound : ∀ i : Fin 994, value oddData i < 2^994 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem oddProduct : cancelFactors (fun d => decide (¬ Even d)) (2^994) ((2^994)^994)
    (pack (2^994) (value oddData) 994) 993 = 1 := by decide

theorem oddChecked : ∀ i < 994, value oddData i = count (fun d => decide (¬ Even d)) 993 i :=
  decode (fun d => decide (¬ Even d)) (by decide) (by decide) (by decide) oddData
    (fun i h => oddBound ⟨i,h⟩) oddProduct

abbrev Row := ℕ × List ℕ

def validRow (n : ℕ) (r : Row) : Bool :=
  if n ≤ 1 then true else
    decide (0 < r.1 ∧ r.1 < n ∧ r.1 < 215 ∧ n-r.1 < 994) &&
      primeCode (value ordinaryData r.1 + value oddData (n-r.1)) r.2

def Good (n : ℕ) := 1 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k+m=n ∧
    (Fintype.card (Nat.Partition k)+(distincts m).card).Prime

theorem good_of_row (n : ℕ) (r : Row) (h : validRow n r = true) : Good n := by
  intro hn
  rw [validRow,if_neg (by omega : ¬ n ≤ 1)] at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hnk,h1,h2⟩,hp⟩ := h
  have ho := (ordinaryChecked r.1 h1).trans (count_all r.1 214 (by omega))
  have hd := (oddChecked (n-r.1) h2).trans (count_distinct (n-r.1) 993 (by omega))
  exact ⟨r.1,n-r.1,hk,by omega,by omega,by simpa only [← ho,← hd] using primeCode_sound hp⟩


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


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block4 : Covered 4 := advance
  [(0,[]),(1,[4]),(1,[4]),(1,[6])] start (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block8 : Covered 8 := advance
  [(1,[6]),(3,[10]),(1,[10]),(4,[14])] block4 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block12 : Covered 12 := advance
  [(1,[14]),(6,[26]),(1,[22]),(1,[26])] block8 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block16 : Covered 16 := advance
  [(3,[26]),(1,[38]),(1,[46]),(5,[38])] block12 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block20 : Covered 20 := advance
  [(2,[58]),(11,[122]),(1,[94]),(3,[82])] block16 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block24 : Covered 24 := advance
  [(4,[86]),(6,[86]),(3,[134]),(3,[158])] block20 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block28 : Covered 28 := advance
  [(5,[142]),(3,[214]),(4,[218]),(1,[386])] block24 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block32 : Covered 32 := advance
  [(1,[446]),(1,[514]),(4,[394]),(4,[454])] block28 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block36 : Covered 36 := advance
  [(5,[458]),(1,[898]),(12,[362]),(5,[694])] block32 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block40 : Covered 40 := advance
  [(2,[1174]),(1,[1522]),(12,[538]),(1,[1966])] block36 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block44 : Covered 44 := advance
  [(16,[746]),(12,[746]),(1,[2854]),(12,[934])] block40 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block48 : Covered 48 := advance
  [(3,[2858]),(3,[3226]),(5,[2866]),(1,[5182])] block44 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block52 : Covered 52 := advance
  [(4,[4106]),(3,[5186]),(1,[7318]),(7,[4126])] block48 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block56 : Covered 56 := advance
  [(1,[9166]),(5,[6542]),(15,[2578]),(1,[12758])] block52 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block60 : Covered 60 := advance
  [(1,[14218]),(12,[4762]),(2,[15838]),(9,[8254])] block56 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block64 : Covered 64 := advance
  [(6,[12778]),(11,[8306]),(3,[21766]),(6,[17638])] block60 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block68 : Covered 68 := advance
  [(3,[4,4,34,394,521,13397]),(3,[4,6,6,6,10,10,22,527,14851]),(3,[4,6,5482,775,16447]),(16,[9626])] block64 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block72 : Covered 72 := advance
  [(5,[4,10,10,14,94,1803,16451]),(14,[14486]),(6,[4,6,10,1214,1801,18211]),(1,[4,4,4,4,4,2062,781,32993])] block68 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block76 : Covered 76 := advance
  [(1,[4,4,4,4,4,4,4,4,4,142,789,36353]),(24,[10466]),(14,[4,6,10,22,74,523,12211]),(5,[4,14,4714,1799,32999])] block72 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block80 : Covered 80 := advance
  [(4,[4,10,8006,4871,40031]),(3,[4,4,4,4,4,4,1514,783,48449]),(5,[4,4,6,7342,521,44053]),(1,[4,4,4,6,6,22,178,4367,70489])] block76 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block84 : Covered 84 := advance
  [(3,[4,4,6,106,202,523,64237]),(18,[4,4,14,1202,521,16829]),(16,[4,4,4,4,10,562,781,22481]),(4,[4,4,6,34,758,523,77317])] block80 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block88 : Covered 88 := advance
  [(1,[4,4,4,10,22,22,46,525,55661,517,111323]),(3,[4,4,6,6,10,10,226,527,101701]),(12,[4,6,16174,775,48523]),(12,[4,14,26,586,1289,53327])] block84 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block92 : Covered 92 := advance
  [(3,[4,4,4,4,4,4,4162,781,66593,517,133187]),(1,[4,6,6,19298,521,173683]),(7,[4,4,4,6,9278,1291,111337]),(13,[4,4,14,5042,521,70589])] block88 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block96 : Covered 96 := advance
  [(4,[4,4,14,12406,519,86843,1285,173687]),(12,[4,4,6,10,3098,523,92941]),(5,[4,4,4,26,3646,1291,189593]),(16,[4,274,566,1287,77543])] block92 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block100 : Covered 100 := advance
  [(1,[4,4,106,2998,521,317789]),(3,[4,4,6,26,3742,523,291877]),(16,[4,4,4,6,62,274,4365,101929]),(13,[4,26,26,862,1801,145679])] block96 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block104 : Covered 104 := advance
  [(39,[4,62,1438,519,44579]),(3,[4,4,4,6,6,11366,1293,409177]),(1,[4,4,4,58,62,146,781,525017]),(1,[4,6,6,6,6,6,6,34,46,787,570079])] block100 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block108 : Covered 108 := advance
  [(18,[4,6,6,6,6,34,106,527,145963]),(5,[4,4,4,6,6,14,14,274,1297,483337]),(1,[4,4,10,26,5602,779,728261]),(20,[4,4,4,6,13306,1291,159673])] block104 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block112 : Covered 112 := advance
  [(16,[4,6,6,10,10,1094,781,246151]),(14,[4,6,22,9634,521,317923]),(5,[4,14,22,9458,521,728267]),(24,[4,4,6,10,5354,1803,160621])] block108 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block116 : Covered 116 := advance
  [(12,[4,14,22,86,146,1291,483407]),(3,[4,6,22,4,4,4,4,4,10,206,1551,16481,521,1087747]),(5,[4,6,10,10,74,362,781,1004551]),(17,[4,6,10,4,4,4,4,1706,779,13649,3849,409471])] block112 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block120 : Covered 120 := advance
  [(35,[4,34,6338,519,107747]),(13,[4,142,9458,1799,671519]),(3,[4,6,10,22,38,514,3853,1611391]),(12,[4,4,10,254,674,1801,427991,1285,855983])] block116 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block124 : Covered 124 := advance
  [(7,[4,106,4,6,22,394,1289,13003,3335,1378319]),(1,[4,4,4,4,4,6,6,10,10,14,94,6679,2368801]),(14,[4,4,6,6,10,10306,1549,927541]),(33,[4,6,6,10,4822,1547,216991])] block120 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block128 : Covered 128 := advance
  [(6,[4,4,10,10,4,6,6,2258,521,20323,779,2032301]),(3,[4,4,6,4,6,4,22,3482,1287,38303,519,229819,521,2757829]),(7,[4,6,118,12398,777,2194447]),(1,[4,10,26,4,4,4,4,6,6,398,1295,28657,521,3725411])] block124 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block132 : Covered 132 := advance
  [(4,[4,6,10,4,6,6,11878,1289,106903,777,3207091]),(3,[4,4,6,566,2194,1291,3725413]),(20,[4,6,6,6,10,58,278,3855,1088371]),(1,[4,4,4,4,4,4,4,4,46,46,74,791,5010689])] block128 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block136 : Covered 136 := advance
  [(36,[4,4,4,14,146,178,781,363833]),(8,[4,4,4,14,14,17638,781,3457049]),(33,[4,6,6,26,4574,779,535159]),(14,[4,4,4,4,4,4,4,4,4,9986,787,1278209,517,2556419])] block132 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block140 : Covered 140 := advance
  [(35,[4,6,4,6,6,9998,777,89983,519,539899]),(13,[4,6,6,34,94,446,781,3207187]),(3,[4,542,4,4,4,4,4,4,4,4,4,4,26,791,13313,1287,7215647]),(3,[4,4,4,4,4,4,4,4,4,4,4,14,1082,793,3877889,517,7755779])] block136 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block144 : Covered 144 := advance
  [(6,[4,10,178,15082,521,6711491]),(1,[4,4,14,106,13918,523,10327157]),(1,[4,4,4,6,4,4,22,20998,521,461957,1803,11086969]),(3,[4,6,6,1046,2194,3083,10327159])] block140 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block148 : Covered 148 := advance
  [(16,[4,14,26,4,4,4,5938,777,23753,1289,4323047]),(7,[4,10,4,6,158,3778,521,895387,2823,8953871]),(14,[4,4,10,4,6,6,142,454,523,290107,5895,2901071,1285,5802143]),(4,[4,118,4,4,4,6,6,6,6,334,1297,108217,1287,12769607])] block144 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block152 : Covered 152 := advance
  [(3,[4,6,6,14,278,1678,781,14694247]),(13,[4,4,6,6,34,38,46,58,1297,7755877]),(29,[4,4,4,4,6,62,3442,3343,2560849]),(3,[4,4,6,10,22,4,4,38,38,38,523,27437,1549,18108421])] block148 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block156 : Covered 156 := advance
  [(5,[4,4,1654,10214,519,8446979,2821,16893959]),(4,[4,4,10,46,4,6,158,178,3337,42187,523,19406021]),(33,[4,194,4,4,6614,519,13229,519,2566427]),(37,[4,6,6,14,4,4,10,10,326,523,16301,779,2053927])] block152 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block160 : Covered 160 := advance
  [(29,[4,4,4,6,6,4,6,142,262,777,55807,777,1004527,519,4018109]),(17,[4,4,6,202,17042,523,10327453]),(41,[4,4,4,4,10,4,4,26,926,521,24077,781,1926161]),(24,[4,146,4,4,4,74,334,779,49433,519,7217219])] block156 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block164 : Covered 164 := advance
  [(84,[4,6,22,4,6,22,62,394,779,403063,777,26602159]),(5,[4,4,4,4,4,10,14,4,4,4,6,10,466,3341,27961,1553,31316321]),(12,[4,4,6,6,62,62,1202,527,20792197]),(12,[4,4,6,6,26,4,10,9518,2823,47591,1549,22272589])] block160 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block168 : Covered 168 := advance
  [(53,[4,4,4,6,362,694,1805,1507369]),(6,[4,6,10,302,16922,3083,38328331]),(24,[4,4,158,4,6,12554,775,37663,521,11901509]),(5,[4,6,4,4,4,4,4,4,4,4,86,1418,789,7804673,775,46828039])] block164 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block172 : Covered 172 := advance
  [(3,[4,6,6,1142,11114,1291,57114847]),(5,[4,6,10,14,62,86,382,1551,53466631]),(5,[4,10,10,26,4,4,22,3994,521,87869,523,57114851]),(12,[4,4,6,38,46,14618,525,38328397])] block168 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block176 : Covered 176 := advance
  [(7,[4,6,4,4,10,4,4,6,6,6,6,26,226,529,475957,519,4759571,1285,9519143,519,57114859]),(20,[4,4,4,886,14414,779,25541609]),(5,[4,10,122,262,1858,2827,74236391]),(16,[4,10,10,26,4,4,4,4,10,22,134,523,14741,517,29483,1285,58967,1803,38328551])] block172 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block180 : Covered 180 := advance
  [(12,[4,4,10,10,14,34,8986,3343,53466701]),(16,[4,4,10,22,26,4,6,6,46,74,779,15319,781,43812341]),(33,[4,6,838,11698,521,14704387]),(1,[4,26,74,4,10,46,1198,2569,137771,1289,132535703])] block176 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block184 : Covered 184 := advance
  [(29,[4,4,6,482,15406,523,22277077]),(1,[4,4,4,4,4,6,14,4,4,14,22,1454,1801,111959,2821,223919,4369,150473569]),(5,[4,4,6,22,4,6,4,4,34,4618,521,157013,775,942079,523,124354429]),(7,[4,6,6,6,6,10,22,4,4,6,2182,1545,13093,785,116658631])] block180 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block188 : Covered 188 := advance
  [(9,[4,6,6,6,386,20998,525,109420579]),(4,[4,4,22,4,26,122,4594,521,3643043,521,160293893]),(3,[4,6,6,26,4,4,4,34,58,394,781,776969,523,181810747]),(38,[4,10,58,74,3622,2827,19432031])] block184 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block192 : Covered 192 := advance
  [(56,[4,6,10,4,4,4,4,6,6,10,586,7441,210961,2825,6328831]),(38,[4,6,6,34,4,6,10,14,694,1547,72871,1291,22298527]),(17,[4,14,26,1006,2102,1291,96214847]),(35,[4,4,6,6,26,4,22,34,358,521,66947,525,31331197])] block188 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block196 : Covered 196 := advance
  [(20,[4,4,4,4,4,1402,8042,783,90199073]),(5,[4,22,22,74,4,22,26,194,1289,27743,1291,248410823]),(20,[4,4,10,1202,17074,779,102614741]),(39,[4,6,14,26,4,4,62,926,521,57413,523,31347499])] block192 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block200 : Covered 200 := advance
  [(38,[4,778,4,6,6,26,394,523,46099,1287,35865023]),(1,[4,6,6,14,4,4,446,7226,521,3222797,779,406072423]),(20,[4,4,4,6,4,6,6,46,4,6,6,6,26,38,525,13339,523,5522347,2827,132536329]),(4,[4,4,4,4,4,6,4,4,6,4,6,334,662,1289,331663,521,3979957,1295,382075873])] block196 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block204 : Covered 204 := advance
  [(23,[4,4,6,4,4,6,46,4,4,4,26,38,38,523,18773,517,37547,1291,10362973,1545,124355677]),(49,[4,14,4,4,4,10,10,17162,523,858101,517,1716203,1287,24026843]),(24,[4,4,6,6,6,62,62,2554,529,132537277]),(13,[4,4,6,6,6,82,346,734,1809,281138149])] block200 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block208 : Covered 208 := advance
  [(16,[4,6,26,82,346,898,9997,248411047]),(17,[4,4,4,6,2498,16574,1293,248411113]),(3,[4,46,554,4,6,6,74,146,523,48619,521,619503299]),(4,[4,4,6,6,10,10,26,26,8146,531,619503301])] block204 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block212 : Covered 212 := advance
  [(38,[4,10,1546,20506,521,79255691]),(7,[4,6,14,22,4,4,4,4,6,166,634,2831,1262929,779,583473199]),(38,[4,4,6,6,10,502,3994,1807,90224461]),(39,[4,10,4058,8894,1801,90229631])] block208 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block216 : Covered 216 := advance
  [(14,[4,14,4,4,14,58,62,2602,525,32748773,1287,458482823]),(5,[4,6,4,6,6,6,6,6,10,10,22886,531,139032451,519,834194707]),(7,[4,4,6,6,6,10,22,214,2474,531,786212461]),(39,[4,4,4,6,10,10,4,4,4,4,10,22,26,34,783,97241,517,194483,5903,116689801])] block212 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block220 : Covered 220 := advance
  [(37,[4,4,4,6,6,6,4,10,10,22,58,82,1805,653951,1295,141253417]),(6,[4,6,2498,4,6,6,22,22,122,525,132859,521,995645347]),(64,[4,10,10,118,19718,523,29084051]),(3,[4,4,4,6,142,158,19814,1295,1333640713])] block216 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block224 : Covered 224 := advance
  [(35,[4,1234,4,4,4,6,13918,1291,167017,519,206098979]),(29,[4,4,10,4,4,4,4,10,46,17282,783,15899441,521,317988821]),(4,[4,4,4,6,6,6,26,4,6,10,46,1546,2571,533371,781,374426443,519,1497705773]),(17,[4,6,614,4,4,10,14,26,26,34,783,402221,521,740891083])] block220 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block228 : Covered 228 := advance
  [(1,[4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,4,6,20318,1545,121909,799,1997357057]),(52,[4,4,4,22,38,4,4,4,4,7214,779,57713,523,48248069,517,96496139]),(4,[4,4,4,14,4,4,4,26,26,58,1718,783,33679673,779,1886061689]),(32,[4,4,4,4,22,106,4,4,4,4,4,4,4,4,4,4,4,4,4,10,797,40961,1289,47760527,777,382084217])] block224 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block232 : Covered 232 := advance
  [(3,[4,19802,4,4,4,10,22,514,781,113081,519,2239229963]),(23,[4,4,4,10,14,526,20122,783,740892041]),(7,[4,6,10,194,622,4414,781,1997357071]),(53,[4,4,4,4,4,6,6,38,4,4,4,10,1214,779,24281,2579,132865633])] block228 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block236 : Covered 236 := advance
  [(11,[4,14,34,634,4,23602,517,23603,523,1780751939]),(1,[4,4,4,4,4,4,4,4,4,4,4,4,22,62,4766,2569,1625207,793,3328423937]),(3,[4,4,4,6,6,5602,4,4,4,4,6,10,10,26,5905,15601,1295,3146284873]),(7,[4,4,14,26,382,521,34763,4,4,6,6,2122,523,38197,1287,2655684623])] block232 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block240 : Covered 240 := advance
  [(43,[4,6,6,10,38,4,22,178,202,1801,197759,2573,338167891]),(56,[4,10,478,4,4,4,26,1294,779,67289,1801,160820711]),(43,[4,4,4,14,674,4,4,4,5062,777,20249,781,382139129]),(7,[4,6,10,10,4,4,26,38,74,1214,525,22189493,1547,3328423951])] block236 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block244 : Covered 244 := advance
  [(6,[4,4,4,6,6,4,4,4,4,74,398,878,783,51717713,1293,3723675337]),(3,[4,4,9182,4,6,106,1594,777,253447,521,4654300709]),(16,[4,4,4,14,326,4,4,4,4,4,6,10,1082,777,16231,779,259697,781,2370514217]),(37,[4,398,4,4,674,2762,521,1861589,1287,740912423])] block240 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block248 : Covered 248 := advance
  [(3,[4,6,10,10,10,22,26,4,4,4,6,10,14,122,4367,51241,529,5495597251]),(5,[4,4,10,14,8458,17566,523,2600031491,1285,5200062983]),(43,[4,4,14,58,4,4,4,4,4,4,4,6,3974,2575,190753,519,763013,523,619566557]),(4,[4,6,4,4,4,4,26,34,58,19946,785,1022671313,775,6136027879])] block244 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block252 : Covered 252 := advance
  [(18,[4,4,6,4,6,74,4,4,4,10,22,86,118,783,1116281,777,247814383,521,2973772597]),(13,[4,514,4,6,34,4,6,14,62,122,779,79423,521,8101147,1799,4163989559]),(6,[4,4,6,38,2386,4,4,4,6,6,662,1293,23833,525,6482671333]),(17,[4,3386,4,4,4,10,38,2894,521,274931,1285,549863,1285,1099727,1287,3723675623])] block248 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block256 : Covered 256 := advance
  [(4,[4,4,6,6,62,1726,16754,1551,8067955717]),(72,[4,6,6,10,194,4,6,6326,519,18979,3341,165686671]),(3,[4,6,6,10,14,22,4,4,4,314,2182,779,1370297,783,9496158211]),(6,[4,6,6,6,6,6,4,26,214,12602,1289,17529383,527,8519280139])] block252 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block260 : Covered 260 := advance
  [(10,[4,4,6,10,134,158,4,4,4,6,26,146,1805,22777,3599,7233519661]),(7,[4,4,4,6,26,5578,20674,1807,8994926617]),(36,[4,4,6,10,9134,13766,2573,1886079661]),(14,[4,6,6,22,62,4,4,6,10,10,7438,525,1115701,525,6848172739])] block256 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block264 : Covered 264 := advance
  [(7,[4,11734,4,4,6,326,922,1291,901717,1799,10580747279]),(5,[4,10,26,1046,4,4,6,4,4,4,6,10,254,2829,15241,521,182893,2827,12434895071]),(35,[4,6,6,6,10,22,334,10118,3857,2509213411]),(3,[4,26,4,4,4,4,4,6,6,6,38,4,4,4,4,10,22,82,781,18041,517,36083,2577,148084633,519,592338533,519,15400801859])] block260 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block268 : Covered 268 := advance
  [(3,[4,74,94,4,6,4,6,26,34,1174,779,778363,775,4670179,521,16242882563]),(3,[4,6,6,718,4,6,4,4,34,146,178,523,441797,775,2650783,523,17129359747]),(36,[4,4,6,6,82,4,4,4,10,22,38,482,781,1007381,517,2014763,525,2973790189]),(20,[4,4,6,586,4,4,6,6,6,22,62,118,529,2172853,523,7639751149])] block264 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block272 : Covered 272 := advance
  [(13,[4,4,4,4,4,6,10522,4,4,38,614,521,23333,1809,11784471649]),(56,[4,6,6,6,10,4,4,14,22,4,4,14,26,74,523,13469,1291,4148453,781,1120082311]),(1,[4,10,26,58,4,10,14,22,17074,1547,6573491,2827,24782061071]),(1,[4,4,10,14,58,158,4,4,6,10,46,118,2829,81421,527,26114971541])] block268 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block276 : Covered 276 := advance
  [(29,[4,6,6,4162,4,10,4,4,6,6,10,14,26,527,16381,1543,163811,1547,6136032439]),(3,[4,6,22,4,4,4,14,38,746,1994,525,197840693,517,395681387,777,26114971543]),(24,[4,4,4,4,6,6,6,6,26,4,6,202,1762,777,533887,1301,8994928177]),(4,[4,14,38,38,298,4,4,6,6,10,14,58,2575,36541,1293,27517053887])] block272 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block280 : Covered 280 := advance
  [(1,[4,4,4,10,10,3326,4,10,46,886,521,101891,783,33888946601]),(53,[4,6,10,10,22,46,278,802,529,2115295051]),(77,[4,6,26,422,4,10,82,166,1801,34031,779,560082199]),(32,[4,6,10,262,4,6,562,2306,777,1943959,3851,7639758871])] block276 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block284 : Covered 284 := advance
  [(44,[4,4,4,6,6,6,14,26,82,10334,2581,4164064633]),(36,[4,4,10,14,22,34,4,4,10,22,58,82,525,261581,527,6848190581]),(1,[4,4,4,4,4,14302,1285,14303,1285,28607,4,6,4,4,4,10,58,58,781,33641,1287,201847,779,46193897033]),(3,[4,4,4,4,4,4,4,4,4,4,4,4,4,10,4,4,22,194,502,523,1071269,797,21939589121,517,43879178243])] block280 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block288 : Covered 288 := advance
  [(13,[4,22,4,4,6,6,10,2974,9346,527,1250775181,1287,27517053983]),(23,[4,46,4,4,4,26,298,779,15497,4,4,12014,519,24029,1801,17129360999]),(4,[4,4,4,4,6,14,586,4,10,4,4,4,4,6,6,14,14,14,1299,49393,519,493931,779,6078314887,519,24313259549,517,48626519099]),(4,[4,4,4,4,4,4,4,4,6,866,4,4,4,6,22,22,106,2575,153913,1811,12795711169,519,51182844677])] block284 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block292 : Covered 292 := advance
  [(7,[4,6,22,158,4,4,6,362,8158,523,8859589,2827,46193897047]),(20,[4,4,4,4,4,4,4,6,14,118,614,1018,4889,24782061697]),(23,[4,6,14,14,16922,17938,1549,22310692447]),(23,[4,6,1318,4,6,6,58,22786,523,5947147,777,23515019239])] block288 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block296 : Covered 296 := advance
  [(39,[4,4,4,4,3566,4,6,6,10,26,634,2829,370891,781,10580778449]),(14,[4,6,14,46,206,4,10,4,6,6,26,358,779,41887,4871,418871,3853,41676826759]),(8,[4,4,4,4,22,4,4,10,22,4,4,26,4,4,6,6,1646,1803,29629,521,1540709,1801,169477991,1285,338955983,781,59656253009]),(38,[4,4,6,6,6,26,38,525,13339,4,4,22,22354,521,491789,1287,13119946943])] block292 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block300 : Covered 300 := advance
  [(17,[4,4,4,6,10,1954,4,6,6,6,58,454,781,355483,3343,41676826921]),(3,[4,6,6,6,6,6238,4,4,6,14,14,14,86,527,176989,1295,89428647943]),(43,[4,4,4,4,10,10,4,4,4,4,26,278,2038,521,3682667,777,29461337,521,1473066851,777,11784534809]),(6,[4,4,4,4,4,10,1174,4,4,106,8542,521,905453,785,85040145761])] block296 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block304 : Covered 304 := advance
  [(3,[4,6,4,6,4,4,7034,4,4,46,46,194,523,205253,519,1443749603,1285,2887499207,775,17324995243,519,103949971459]),(18,[4,4,4,4,4,4,4,6,6,6,6,6,6,14,254,1234,1313,51182845057]),(1,[4,4,4,4,4,4,4,4,4,6,10,26,4,6,698,1214,521,1271059,3083,495713011,787,126902530817]),(29,[4,4,6,86,4,4,6,2902,7162,523,62352373,523,32173824469])] block300 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block308 : Covered 308 := advance
  [(1,[4,10,4,4,4,6,4,6,6,10,398,779,17911,4,4,4,10,10,326,523,16301,517,32603,1805,14014855993,519,140148559931]),(20,[4,10,14,2026,4,4,4,10,22,46,158,783,799481,2827,56691197711]),(4,[4,4,6,26,4,4,14,346,4,4,4,26,3394,779,176489,523,854912717,1547,133366383853]),(21,[4,6,6,22,202,4,6,10,26,15298,779,2983111,2573,59656253779])] block304 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block312 : Covered 312 := advance
  [(4,[4,6,6,46,4,4,4,4,6,6,4,4,6,6,118,2326,525,2470213,1807,355710673,779,147264218623]),(3,[4,4,14,4,4,6,6,6,6,14,622,16462,531,5805719389,521,162560142893]),(54,[4,4,4,4,4,4,5186,4,4,22,26,262,523,74933,783,6217640609,517,12435281219]),(17,[4,4,6,4,4,4,62,3158,4,10,22,346,2825,19031,781,7452387353,521,89428648237])] block308 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block316 : Covered 316 := advance
  [(1,[4,6,6,10,22,22,6506,11734,785,207839472391]),(56,[4,10,10,10,46,62,4,26,38,298,1289,73607,2831,13120447751]),(5,[4,6,10,362,4,4,6,38,4,4,6,22,2306,1291,152197,1547,34700917,779,188425979311]),(15,[4,6,8926,4,6,6,4,4,6,10,10,10,334,527,250501,777,4509019,777,120742510783])] block312 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block320 : Covered 320 := advance
  [(17,[4,4,4,6,6,10,46,3662,15154,3603,114872472361]),(48,[4,6,4,4,4,6,6,4,6,634,4,4,4,4,10,26,58,783,30161,1545,57366223,2573,4130368057,775,24782208343]),(5,[4,4,6,6,6,202,262,4,6,4,6,6,6,6,6,10,22,785,26731,519,160387,529,229184682877]),(32,[4,4,6,26,4,82,362,519,14843,4,4,6,6,6,502,1805,27109,525,62771106373])] block316 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block324 : Covered 324 := advance
  [(13,[4,4,10,14,22,26,1954,17462,1807,85387171871,1285,170774343743]),(12,[4,4,10,34,4,4,4,6,26,4,34,178,1174,1289,1776263,1293,554194057,523,188425979381]),(3,[4,4,4,4,4,4,6,26,4,10,82,86,13942,523,122898731,1299,306755232577]),(87,[4,10,9502,4,22,8042,1287,88463,521,4202877131])] block320 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block328 : Covered 328 := advance
  [(12,[4,4,758,15154,4,4,4,10,10,10,38,783,19001,523,218259394733]),(36,[4,6,6,6,10,14,26,1354,8354,787,69479758531]),(1,[4,6,10,4,5098,4,6,4,4,4,4,4,4,38,734,785,446273,1543,2677639,1287,13650603623,3081,409518108691]),(17,[4,4,6,218,4,4,4,6,10,10,4,4,4,6,14,38,158,5903,252169,1807,151301401,523,197902232509])] block324 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block332 : Covered 332 := advance
  [(44,[4,4,4,4,86,358,842,2078,1291,6733628087,777,53869024697]),(35,[4,6,934,4,6,10,14,38,38,842,527,31916011,777,89428662823]),(4,[4,4,4,4,4,6,14,1018,1293,85513,4,4,4,6,118,1774,1293,1255993,521,429614917637]),(1,[4,4,4,4,4,10,4,6,4,4,4,4,4,226,326,1838,785,541665953,775,3249995719,783,519999315041])] block328 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block336 : Covered 336 := advance
  [(12,[4,4,6,10,454,6218,15206,527,321945841741]),(36,[4,4,4,1502,1646,4,46,914,1287,21023,781,103949989433]),(1,[4,6,26,674,1438,4,58,1094,1287,31727,1549,599628687919]),(5,[4,4,22,20446,4,4,14,38,82,106,525,1156037,1289,259999657523,1285,519999315047])] block332 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block340 : Covered 340 := advance
  [(13,[4,4,6,14,22,3722,4,26,106,314,521,216347,527,372022512709]),(6,[4,6,6,326,3398,4,4,14,7814,521,109397,525,545329385803]),(29,[4,4,34,4,10,62,254,521,39371,4,4,6,6,10,34,46,2575,70381,523,188425983869]),(4,[4,4,4,178,4,4,6,10,22,4,6,22,106,802,779,1402699,525,925781341,779,659156314793])] block336 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block344 : Covered 344 := advance
  [(35,[4,6,34,4,6,6,6,6,6,4,6,34,142,862,779,3121303,527,1516953259,777,154729232419]),(24,[4,398,4,4,10,34,4,4,4,4,4,6,4,4,4,6,38,94,1293,21433,2831,2057569,523,699573461,1799,278430237479]),(32,[4,4,4,4,6,6,10,886,4,4,6,6,6,6,10,766,3601,620461,11027,197902240561]),(12,[4,4,6,1726,4,4,10,10,4,14,58,2594,1289,526583,3593,26329151,1285,52658303,3339,545329385869])] block340 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block348 : Covered 348 := advance
  [(13,[4,4,6,6,778,4,4,6,14,86,21562,525,38940973,525,545329385893]),(49,[4,22,1198,4,122,178,1382,3337,7502879,1289,98872939463]),(5,[4,4,4,4,6,9578,4,4,4,4,6,4,4,58,1366,521,79229,1293,3802993,1807,874201606897]),(5,[4,4,6,38,4,4,4,4,122,4058,4058,783,4018036817,1291,916112394277])] block344 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block352 : Covered 352 := advance
  [(76,[4,4,4,142,2966,4,4,6,38,302,523,34429,781,29001061577]),(17,[4,6,6,6,6,178,4,6,134,4,4,10,9866,519,49331,1285,98663,777,39662527,783,571854314287]),(16,[4,14,4,4,22,22,26,118,274,1766,529,44907822389,1287,628709513447]),(69,[4,4,346,794,519,137363,4,4,6,6,6,22,298,527,177013,5895,48630073439])] block348 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block356 : Covered 356 := advance
  [(1,[4,4,4,4,4,4,4,4,4,4,4,4,4,6,6,6,10,4,10,134,3758,1801,1258931,7461,1392276971521]),(37,[4,4,4,6,46,4,4,4,4,4,4,4,6,14,4,4,46,58,134,523,178757,1301,480498817,521,66308836747,519,265235346989]),(17,[4,4,4,6,6,6,6,4,4,4,4,6,2638,4,4,4,4414,777,17657,523,279474997,519,1117899989,1809,724399192873]),(7,[4,4,4,4,6,4,4,4,10078,4,6,10,4,4,4,5218,777,20873,1545,626191,779,25243011593,1545,302916139117,519,1211664556469])] block352 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block360 : Covered 360 := advance
  [(23,[4,4,6,6,4,4,6,146,4,4,10,10,14,46,2362,527,19014101,523,16656352477,523,599628689173]),(51,[4,4,4,4,206,2606,4,6,22,62,74,1291,75703,783,162560382833]),(1,[4,4,4,4,4,4,4,4,4,6,6,3118,6669,112249,4,4,4,4,4,6,6,1774,1809,255457,785,1835186738753]),(6,[4,4,4,4,4,62,4,6,6,6,466,1291,12583,4,62,3946,1287,122327,781,381731678969,517,763463357939,2821,1526926715879])] block356 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block364 : Covered 364 := advance
  [(14,[4,4,6,134,4,4,6,118,134,1545,23719,4,4,14474,519,28949,1287,1373282663,1547,1104119261053]),(49,[4,4,10,106,706,4,4,10,10,38,614,525,583301,781,218259568181]),(4,[4,4,10,26,674,4,10,1294,6778,2825,21926831,525,1921228932221]),(4,[4,14,4,4666,8146,15118,1289,143655907463,519,2011182704483])] block360 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block368 : Covered 368 := advance
  [(1,[4,74,4,1714,4,4,4,4,4,4,4,6,6,4,6,5506,775,16519,3349,19029889,519,32617229747,2823,2413675001279]),(43,[4,194,298,382,4,4,4,46,698,779,64217,1291,354545010983]),(3,[4,4,4,4,4,4,6,10,46,106,4,82,4,4,4,4,4,4,6,262,2577,25153,519,2062547,1815,2413675001281]),(17,[4,58,4,4,4,6,6638,1291,79657,4,6,6,10,46,278,2573,287731,1289,1329347719487])] block364 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block372 : Covered 372 := advance
  [(4,[4,10,10,14,26,634,1142,6134,3601,2525925533951]),(40,[4,4,4,4,6,6,6,34,1294,4,6,6,22,34,62,2829,104347,2581,495811866097]),(14,[4,6,142,746,4,6,4,10,26,4,6,4714,775,14143,4361,1838591,519,11031547,779,1752890755207]),(4,[4,6,34,4,62,3862,519,119723,4,4,10,34,34,82,525,236981,523,2893951778827])] block368 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block376 : Covered 376 := advance
  [(12,[4,4,4,4,4,4,6,4,6,6,6,4,4,4,6,4,4,4,6,22,146,878,3599,8460409,1291,203049817,779,10964690119,2833,2105220502849]),(18,[4,4,166,362,698,4,4,14,5702,521,79829,525,1674182409533]),(18,[4,4,4,4,4,4,4,4,46,4,6,10,4,4,4,4,4,4,6,10,20674,5395,9923521,1545,297705631,519,13694459027,785,1752890755457]),(37,[4,4,6,6,4,10,10,302,4,4,10,10,14,26,614,2575,2793701,2827,21092442551,1547,759327931837])] block372 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block380 : Covered 380 := advance
  [(23,[4,6,58,86,86,4,1418,6694,1287,4746047,525,1526926717123]),(1,[4,6,6,22,142,5422,4,4,298,382,521,113837,1551,4338469000207]),(5,[4,6,6,26,38,58,4,4,4,4,6,82,4,6,94,106,521,14947,1295,29415697,1551,3792683476999]),(1,[4,4,4,4,4,4,6,14,4442,4,4,4,4,4,4,4,4,4,4,4,4,4,4,194,799,1589249,1301,4743946406977])] block376 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block384 : Covered 384 := advance
  [(14,[4,58,4,6,6,10,1382,4,4,4,26,146,202,781,766793,781,47686856671,3335,2765837686919]),(5,[4,4,6,34,818,3758,4,4,4,6,2306,2827,27673,527,4338469000213]),(14,[4,4,10,34,46,4,4,4,3622,777,14489,4,62,862,519,26723,525,1513911128771,1285,3027822257543]),(56,[4,4,4,4,4,4,10,14,62,514,4,4,118,214,521,25253,1805,14083345571,781,450667058273])] block380 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block388 : Covered 388 := advance
  [(3,[4,22,38,94,4,4,10,38,82,523,15581,4,4,4,4,6,6,6,82,1809,17713,2829,5422025926439]),(12,[4,4,4,4,4,4,4,4,4,4,6,10,26,5911,49921,4,6,38,4,4,4,4,6,6,26,178,5905,166609,521,18993427,521,3792683477069]),(1,[4,4,4,4,4,4,4,4,10,4,4,4,10,4,4,6,10,458,18406,1549,126449221,779,5057968841,789,6474200116481]),(4,[4,4,6,6,14,1438,11318,11558,1553,5925456572869])] block384 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block392 : Covered 392 := advance
  [(43,[4,4,6,14,4,6,6,1402,4,4,6,14,14,38,178,527,994309,1291,12546190963,3595,1053880040893]),(29,[4,4,4,6,6,94,422,4,4,6,554,1774,523,2948389,1297,2105220507337]),(4,[4,4,82,4,4,4,4,22,1366,781,120209,4,6,6,4,4,6,14,454,523,19069,1289,343243,523,6766787237069]),(24,[4,4,46,4,4,26,122,562,4,10,7058,519,35291,525,31455997613,521,2893951780397])] block388 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block396 : Covered 396 := advance
  [(67,[4,26,478,4,6,218,4,4,4,4,4,94,134,783,100769,777,65902927,521,409520788379]),(14,[4,14,34,4,4,4,4,4,6,14,22,482,23398,4885,20841440929,1289,4960262941103]),(48,[4,6,10,1762,4,4,4,4,4,4,4,4,4,4,4,4,14,62,94,785,326369,785,41775233,1803,1104119408191]),(7,[4,4,6,4,4,6,22,2606,4,4,4,10,10,10,7162,525,1790501,517,3581003,525,615918191989,2569,7391018303869])] block392 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block400 : Covered 400 := advance
  [(21,[4,10,10,22,38,62,4,6,6,10,38,14978,781,12806191,1551,4148565574451]),(35,[4,4,6,262,622,4,6,6,10,10,22,1906,783,4717351,525,2306275165093]),(43,[4,4,4,6,6,106,4,6,38,3862,3986,779,438727063,1807,1674182472409]),(12,[4,4,6,10,46,146,614,694,1318,1555,7072211032141])] block396 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block404 : Covered 404 := advance
  [(25,[4,4,4,4,4,4,6,6,14,14,22,298,4,4,4,4,10,38,118,783,89681,1307,4148565575617]),(17,[4,6,10,4,4,6,14,554,4,4,46,86,4486,523,8873309,3341,206464153813,1545,6193924614391]),(6,[4,14,206,394,4,4,4,4,6,14,34,12938,3345,36950929,523,10496798204747]),(14,[4,10,4,6,14,62,62,4,6,4,4,4,4,4,4,4,4,4,12458,519,24917,785,3189377,2823,19136263,781,772377847207,3591,7723778472071])] block400 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block408 : Covered 408 := advance
  [(18,[4,4,4,6,14,262,818,4,6,14,14,5114,1803,751759,3345,6766787237449]),(67,[4,4,4,4,4,4,26,1814,4,4,6,6,6,14,22,22,22,531,1006237,787,759330589889]),(6,[4,10,62,4,4,14,38,62,523,16493,4,14,34,20534,521,2443547,523,12493440408011]),(52,[4,4,4,4,6,166,4,6,6,1126,4,6,13822,3591,41467,523,420226579,2831,1674182690737])] block404 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block412 : Covered 412 := advance
  [(38,[4,6,4,4,254,4,6,22,4,6,10,14,94,3338,781,16473031,777,1087220047,521,552307783877,775,3313846703263]),(14,[4,6,758,21706,4,4,6,14,74,262,525,407149,523,10048324132579]),(3,[4,10,22,122,19714,4,6,86,1982,777,255679,525,16910729229131]),(3,[4,4,4,4,4,14,1174,4,46,4,4,4,6,38,74,346,1295,2918857,1287,134267423,523,2206819364429,777,17654554915433])] block408 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block416 : Covered 416 := advance
  [(12,[4,4,1018,4,10,22,106,4,4,6,6,26,26,346,527,1052533,1803,6136267391,521,12493440408077]),(13,[4,4,10,10,34,8222,4,1006,3554,1287,1787663,783,12493440408101]),(68,[4,4,6,6274,4,4,4,94,4,6,4,4,4,10,10,10,26,783,13001,775,78007,779,29330633,523,1104122348653]),(16,[4,4,4,6,14,1486,7858,4,6,6,10,542,779,24391,1297,11962163400937])] block412 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block420 : Covered 420 := advance
  [(1,[4,4,6,14,14,226,3554,4,4,10,20182,521,201821,529,23829204869149]),(3,[4,6,10,22,38,718,4,4,22,82,11246,523,10143893,783,22833193070491]),(23,[4,382,2962,4,3994,8894,1799,17761319,521,10048324133699]),(13,[4,4,6,6,22,4058,779,401743,4,4,4,14,4,4,10,82,878,523,359981,779,20158937,1287,16197423654383])] block416 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block424 : Covered 424 := advance
  [(12,[4,6,6,6,4,4,6,10,1202,523,36061,4,6,62,158,1234,1547,9066199,1293,17654554915507]),(6,[4,26,2962,4,10,34,226,1545,19211,4,4,16106,519,32213,1803,23829204869159]),(17,[4,4,10,4,4,22,878,4,4,4,4,4,6,26,46,2798,1291,2509807,779,40156913,523,775670931509,777,15513418630181]),(24,[4,4,4,6,6,10,14,14,14,26,142,206,2038,8731,11962163402281])] block420 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block428 : Covered 428 := advance
  [(43,[4,4,4,4,4,4,4,4,4,6,14,38,482,4,4,4,4,13766,779,110129,2833,84719156089,783,5422025989697]),(4,[4,4,38,38,1238,2606,4,6,6,6,6,326,1293,26407,527,30755396009357]),(41,[4,6,38,4,26,26,38,58,122,9998,527,56791229483,777,6474200161063]),(29,[4,4,6,4,6,14,4,14,13738,1287,96167,4,4,4,4,4,4,4,4,26,142,783,29537,777,236297,1547,954406891159,1801,11452882693909])] block424 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block432 : Covered 432 := advance
  [(33,[4,6,74,4,3314,4,4,4,4,74,4,6,10,1538,777,23071,781,13658033,519,45262721363,1289,10048324142587]),(4,[4,26,4,6,22,22,466,779,169159,4,394,4,6,62,226,521,21019,1287,8281487,521,36423089545259]),(38,[4,4,274,4562,4,10,94,106,566,523,7049531,523,8811829155629]),(13,[4,4,6,10,14,8422,4,6,6,6,4,6,6,38,1658,1547,283519,1291,15310027,1551,27077619952741])] block428 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block436 : Covered 436 := advance
  [(20,[4,6,26,26,4,4,4,4,4,4,22,106,785,37313,4,6,10,118,626,523,554011,781,20961217817203]),(16,[4,6,4,4,6,10,3134,4,6,22,62,4,6,6,2498,521,22483,523,46000219,2573,4324940590381,775,25949643542287]),(1,[4,4,4,4,4,4,6,10,16706,4,6,6,6,6,10,14,38,118,787,6356071,1813,50968570620481]),(48,[4,4,4,2798,13466,4,10,10,3754,521,93851,781,7072211179337])] block432 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block440 : Covered 440 := advance
  [(35,[4,4,4,4,6,10,4,4,12202,517,12203,1285,24407,4,4,4,4,6,10,18562,1807,2227441,1809,13047636596881]),(32,[4,4,4,566,4,4,4,22,4,6,1366,4,4,4,10,10,10,38,783,19001,521,77866099,779,6852216713,779,15513418638233]),(1,[4,6,15206,4,4,4,6,6362,4,4,6,22,262,1803,17293,1545,330054199,519,1320216797,777,60225649845547]),(15,[4,4,4,4,6,74,4,4,4,122,4,4,4,4,4,4,4,4,6,22,38,502,1305,40288513,521,9830397173,517,19660794347,3343,34917570760273])] block436 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block444 : Covered 444 := advance
  [(23,[4,10,262,4,6,6,4502,1545,40519,4,26,4,14,34,158,1289,18803,4359,488879,2827,25949643543311]),(3,[4,14,466,2554,4,626,4,4,26,926,521,24077,519,15072203,523,62784376939523]),(56,[4,4,4,10,4,6,94,466,521,65707,1799,657071,1285,1314143,4,4,4,6,10,10,14,1226,13585,2574601,1287,6766787763887]),(12,[4,6,6,10,4,4,6218,519,12437,4,4,6,4,6,6,14,4,4,4,4,6,1154,1293,27697,779,3489823,1545,41877877,781,46875164062411])] block440 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block448 : Covered 448 := advance
  [(16,[4,6,6,10,4,6,22,122,262,4,6,10,4,6,14,1382,777,29023,521,870691,525,459207657547,1547,41328689179231]),(18,[4,10,1094,4,4,4,5218,777,20873,4,4,10,14,74,134,523,173531,1285,347063,1547,39626025614531]),(32,[4,4,6,6,14,142,4,4,6,14,878,4,22,22,22,26,2571,34607,1549,1276167733,1551,22833193078837]),(102,[4,6,10,22,22,13934,4,4,4,4,10,1042,781,41681,527,1054121243011])] block444 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block452 : Covered 452 := advance
  [(17,[4,10,1874,4,4,62,254,521,15749,4,10,10,12706,521,317651,1803,46875164062631]),(35,[4,6,6,10,4,4,4,4,4,6,6,254,4,4,6,6,6,10,10,14,734,4371,6936301,779,15856384087,779,253702145393,523,22833193085371]),(7,[4,4,14,4,4,10,1282,521,12821,4,62,974,14254,1801,215192639,1291,77251575089333]),(16,[4,202,4,4,4,4,4,4,22,214,785,75329,4,4,22,4,6,26,2122,777,82759,1543,1820699,2821,3641399,1289,55409194944743])] block448 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block456 : Covered 456 := advance
  [(51,[4,4,6,6,6,10,14,4,4,4,6,4,4,6,4,74,298,2174,1289,11985263,1289,143823157,775,862938943,519,3451755773,529,13047636821941]),(5,[4,6,10,4,6,34,62,82,523,129643,4,6,6,10,74,14662,781,24412231,779,94946245905991]),(1,[4,4,4,4,4,4,4,4,14,4,6,6,6,6,662,4,4,4,6,10,22,1838,5903,1213081,783,65047829383,789,116565710254337]),(23,[4,34,118,4,6,10,38,202,3339,57571,4,10,10,10,3386,523,423251,1291,48880168541927])] block452 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block460 : Covered 460 := advance
  [(13,[4,6,278,4,10,14,6134,521,214691,4,4,26,16594,1287,215723,1285,431447,523,77251575089419]),(38,[4,74,4,26,4,14,22,254,3337,19559,4,6,4,6,10,86,194,523,125131,775,750787,521,381800716259,1287,28253253003167]),(72,[4,6,2038,4,226,4,4,6,38,94,914,1293,4897213,519,1106770139,1289,6766792629847]),(3,[4,6,10,10,4,6,6,10,82,4,6,10,4,6,10,14,58,2606,781,7935271,521,238058131,1805,878434503391,779,131765175508651])] block456 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block464 : Covered 464 := advance
  [(95,[4,6,14,34,6418,4,4,4,4,6,10,22,38,46,7443,1153681,1293,2643343902907]),(33,[4,6,4,4,4,4,4,6,14,1322,777,27763,779,444209,4,4,4,6,4,34,62,1226,1289,646103,1291,15506473,777,41328689189143]),(3,[4,4946,20182,4,6,46,4,4,4,4,14,386,781,21617,777,2983147,521,148889123320643]),(7,[4,6,6,6,38,58,4,4,4,4,58,106,781,24593,4,10,22,3274,4361,180071,785,131765175508663])] block460 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block468 : Covered 468 := advance
  [(29,[4,4,6,6,194,10174,4,4,4,4,274,2846,779,1559609,517,3119219,527,55409194949077]),(3,[4,4,4,4,4,6,58,446,4,6,10,4594,7862,523,270885211,1299,168174207315553]),(39,[4,6,6,10,74,4,13162,517,13163,4,6,34,17726,521,904027,527,39626025645331]),(32,[4,4,10,14,862,4,6,6,4,4,4,6,10,14,4,4,6,6,14,482,525,60733,4879,51015721,521,918282979,525,55409194952861])] block464 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block472 : Covered 472 := advance
  [(16,[4,4,4,6,62,802,523,149173,4,38,254,4,10,38,818,3593,77711,1289,375033287,1287,111889681043303]),(43,[4,4,22,8678,13382,4,4,10,2974,521,29741,525,37991717170397]),(17,[4,4,4,6,6,9382,4,6,6,10,14,14,4,6,4,13042,517,13043,519,78259,783,345122191,1295,116565710254633]),(23,[4,6,6,6,6,22,11114,4,4,6,4,6,6,4,4,6,6,6,6,274,527,44389,521,799003,1289,9588037,785,94946245907239])] block468 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block476 : Covered 476 := advance
  [(56,[4,4,10,10,22,74,4,46,4,6,6,10,4,6,6,6,6,1822,1293,147583,779,13282471,519,610993667,783,24867442246901]),(24,[4,6,6,14,166,4,62,4,26,4414,5318,1545,152578739,519,9459881819,781,98931444063103]),(13,[4,4,6,6,6,14,1726,4,22,46,146,13402,523,247521539,1297,161489982646693]),(67,[4,6,694,4,14,26,1502,4,4,26,2386,519,31019,4357,62039,1803,8479614599,777,17654557595119])] block472 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block480 : Covered 480 := advance
  [(36,[4,4,4,4,4,4,6,46,178,4,4,4,6,22,1346,1954,523,43396387,519,173585549,1301,68223286810177]),(48,[4,6,802,4,4,4,14,2426,4,4,4,4,106,622,781,263729,781,17914583513,1545,43102487932279]),(3,[4,4,4,86,4,4,6,74,1238,523,274837,4,4,4,4,4,4,4,4,4,4,4,4,1466,795,3002369,781,283855758565433]),(53,[4,934,4,6,6,6982,4,4,4,10,4,6,6,58,62,779,16183,779,647321,1547,40676356999,519,37991717437067])] block476 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block484 : Covered 484 := advance
  [(12,[4,10,4,4,10,5458,2569,54581,4,10,82,454,8438,523,392662331,3337,214319026883111]),(35,[4,4,4,4,4,4,4,6,10,4,22,22,538,521,65099,4,6,6,6,10,5182,781,699571,1815,87439435255681]),(33,[4,6,6,6,10,14,4,4,4,10,10,26,4,4,4,6,6,4,6,58,3214,521,279619,3341,20132569,525,26172339701,517,52344679403,783,98931444071671]),(1,[4,6,34,446,1894,4,6,26,4,4,4,4,34,1642,521,55829,517,111659,3333,223319,521,17418883,1805,375210787343947])] block480 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block488 : Covered 488 := advance
  [(7,[4,6,26,2602,4,4,6,34,526,523,53653,4,4,4,6,26,362,1293,56473,781,307472846894383]),(51,[4,6,6,6,4,14,34,122,478,4,10,226,502,4361,283631,1805,984143411063,523,53143744197403]),(36,[4,14,4,4,14,14,158,1282,4,146,10162,519,741827,527,7362813980789,1287,103079395731047]),(17,[4,4,4,6,454,4,4,6,6,4,10,4,6,6,10,14,106,7094,783,118434331,3335,1184343311,523,42636359197,2829,232282884905257])] block484 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block492 : Covered 492 := advance
  [(77,[4,10,4222,4,4,4,4,4,4,4,4,4,6,6,4,218,1894,1287,206447,523,7432093,519,29728373,781,951307937,2825,20082110550071]),(6,[4,4,10,34,4,6,10,4,4,6,10,4,4,4,4,4,6,10,14,746,1018,3349,637919521,523,38275171261,777,1148255137831,523,390406746862541]),(6,[4,662,1294,2062,4,4,4,4,14,86,382,781,459929,517,919859,523,406202130845507]),(12,[4,4,6,6,178,2578,7054,4,4,6,6,10,254,525,22861,529,333001437357133])] block488 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block496 : Covered 496 := advance
  [(89,[4,4,4,4,26,514,779,26729,4,4,4,4,6,6,38,4,254,766,519,97283,7441,266166289,519,14228717477363]),(32,[4,4,10,454,982,4,10,26,4,4,6,4,14,62,214,1801,46439,521,557269,521,72444971,525,161489982654941]),(5,[4,10,14,298,5638,4,6,6,6,14,22,8098,1551,16835743,1805,495007377762311]),(13,[4,422,4,4,4,6,14,26,82,586,4,4,4,4,4,6,706,3343,33889,783,222281272123,519,889125088493,1287,375210787344047])] block492 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block500 : Covered 500 := advance
  [(12,[4,4,34,34,38,38,4,4,4,6,6,122,4,6,86,1718,777,221623,1295,973368217,527,406202130845573]),(32,[4,4,4,6,6,4,10,10,38,178,4,4,4,6,4,4,4,6,6,6,22,1094,2577,1299673,1291,31192153,4365,2637296536151,1293,189885350602873]),(67,[4,6,46,4,26,62,86,4,10,14,38,14738,1547,9800771,1803,339675121319,777,46875166742023]),(1,[4,4,4,4,4,4,6,34,4,718,1018,4,4,4,10,22,34,158,783,590921,1289,215959170503,2579,704890732521793])] block496 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block504 : Covered 504 := advance
  [(4,[4,4,10,4,23438,4,4,4,6,38,94,1293,21433,4,4,14,14,662,779,64877,2825,32590743871559,521,651814877431181]),(14,[4,4,4,4,4,6,10,14,106,7441,89041,4,38,106,2026,2518,523,2568589139,1799,457419491051399]),(4,[4,4,2902,4,22,4,6,14,866,4,4,4,4,4,4,6,6,34,62,1301,303553,523,5520414859,519,121449126899,521,704890732521797]),(118,[4,146,4,4,278,862,4,4,4,4,4,4,4,4,6,482,4885,185089,521,22176993803,1285,44353987607,1287,6475682190623])] block500 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block508 : Covered 508 := advance
  [(17,[4,4,4,10,4,6,6,22,254,523,25147,4,6,94,1318,4894,523,454745587,1549,457419491051561]),(35,[4,6,6,6,6,6238,9998,4,4,4,10,22,22,38,3855,91961,529,232282884919843]),(41,[4,6,6,1954,4,4,4,10,10,386,523,19301,517,38603,4,14,4,14,2854,519,19979,519,279707,525,189885350639107]),(105,[4,4,13382,4,4,4,4,6,6,4,14,14,86,1678,523,3535547,1807,509118769,521,13626054733517])] block504 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block512 : Covered 512 := advance
  [(4,[4,4,86,298,4,10,22,9182,4,38,3622,519,68819,2827,34754283191,523,890682769618949]),(6,[4,4,4,4,4,4,4,4,6,542,1805,13009,4,4,6,22,2026,4,4,6,6,6,6,10,38,529,30781,525,4115912197,781,856702428332369]),(12,[4,4,2518,4,4,4,38,1294,4,4,4,6,62,3826,1293,1423273,781,139970359913,521,704890732521869]),(23,[4,4,6,6,4,146,566,23818,4,6,22,22,74,1291,26863,523,13218101993507,1291,475851671766253])] block508 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block516 : Covered 516 := advance
  [(35,[4,6,10,10,10,22,4,4,4,4,4,4,4,4,4,4,38,791,19457,4,4,6,4,4,10,46,694,521,79811,1285,159623,521,1915477,785,307472846909251]),(6,[4,6,6,58,4,4,4,4,4,4,4,4,4,14,26,38,122,262,542,799,1917058544129,523,1000704560035339]),(33,[4,4,10,4,4,4,4,10,10,10,458,523,57251,777,458009,4,10,26,26,4,4,6,6,1294,1291,23293,523,39365171,1801,180296026045391,1285,360592052090783]),(6,[4,4,6,10,14,14,178,4,4,4,4,4,4,4,6,6,22,34,4,6,46,278,777,19183,1305,4132478593,529,1081304348644381])] block512 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block520 : Covered 520 := advance
  [(12,[4,4,10,14,14,58,15374,4,4,6,4,6,6,10,10,10,302,783,339751,521,4077013,3089,890682769619021]),(49,[4,10814,4,4,4,1754,4,4,10,14,4,4,4,4,26,194,781,20177,523,2824781,779,19818663497,4359,214319027056559]),(1,[4,6,6,6,34,46,278,4126,4,4,6,6,6,4502,525,243109,531,1471924663429483]),(18,[4,22,22,4,10,38,4,6,6,10,17522,4,6,7286,519,21859,1805,17235602911,521,3274764553091,1289,792493021848023])] block516 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block524 : Covered 524 := advance
  [(1,[4,4,4,158,4,4,4,4,4,4,6,4258,4881,408769,4,4,22,178,3142,521,3076019,2821,6152039,781,1589330108554313]),(4,[4,14,4,4,6,22,58,278,525,532093,4,4,34,4,4,4,86,16894,779,2905769,521,197592293,1289,1471924663429487]),(5,[4,4,4,4,6,4,4,10,22,1174,13142,4,4,4,9034,777,36137,527,30665097154781,5901,1471924663429489]),(38,[4,14,4,6,122,446,777,81619,4,4,4,6,4,4,38,62,62,422,525,15410597,775,92463583,519,369854333,521,422619971271779])] block520 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block528 : Covered 528 := advance
  [(18,[4,4,4,4,4,4,4,22,82,9286,4,6,158,15154,521,3591499,791,962633441984897]),(1,[4,26,34,4258,4,4,22,4,4,6,10,4,4,4,4,6,6,6,22,326,1811,774577,1547,46474621,2567,1022441663,1285,2044883327,1291,1924272018606887]),(3,[4,4,4,4,4,4,4,4,4,14,22,34,4,4,4,4,5062,777,20249,517,40499,4,6,6,34,446,779,68239,797,1852194376012289]),(23,[4,6,6,6,6,22262,4,4,4,6,146,514,2194,3343,493939609,1551,890682769620199])] block524 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block532 : Covered 532 := advance
  [(14,[4,6,14,94,3218,4,4,4,4,6,10,94,4,6,12202,775,36607,3601,412926961,1293,1311524574011527]),(23,[4,34,458,4,4,6,6,6,394,1549,21277,4,6,4,6,4,10,4,4,6,10,538,1547,16141,519,161411,775,968467,775,5810803,1291,962633441985767]),(33,[4,4,86,4,6,4,4,4,10,10,278,523,13901,517,27803,4,10,10,194,9742,1803,23624351,777,3940966985119,521,677846321440469]),(3,[4,4,4,4,58,142,4,6,4,10,46,214,3337,24611,4,4,4,4,6,6,14,914,1297,460657,521,68023376563,783,2240962117491473])] block528 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block536 : Covered 536 := advance
  [(51,[4,86,4,6,38,20198,1289,1151287,4,10,10,26,26,862,2829,3641951,1289,360592052320583]),(1,[4,4,4,4,4,4,6,10,226,1618,4,6,10,122,218,298,1549,29721031,2839,2608327191289921]),(102,[4,6,10,10,502,9278,4,22,4,4,4,4,6,10,106,3343,12721,1287,279863,527,48880409806051]),(38,[4,4,6,10,4,34,4,4,6,6,82,422,1318,3238,529,332277608557,519,11297438690939,523,677846321456341])] block532 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block540 : Covered 540 := advance
  [(29,[4,4,6,6,4,4,14,14,6742,1801,330359,2821,660719,4,34,4,4,4,4,6,6,26,1322,2577,1237393,519,42071363,1293,1000704560039893]),(5,[4,6,166,1382,4,4,6,14,326,1547,13693,4,4,6,326,566,523,553549,1293,2608327191289927]),(51,[4,2942,4,166,866,2823,71879,4,6,4,6,10,122,394,779,360511,519,2163067,1289,457419491291207]),(16,[4,4,4,6,6,4,26,74,178,1545,85619,777,1541143,4,6,3902,4,82,626,519,25667,777,300457903,521,1852194376012517])] block536 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block544 : Covered 544 := advance
  [(23,[4,4,4,4,6,4,4,6,6,34,58,525,17749,4,6,346,4,94,4,6,26,454,777,17707,519,1664459,3337,1727708443,1295,1471924663430737]),(14,[4,6,4,4,4,4,4,4,6,10,10,4,4,4,4,10,4,6,6,3214,777,28927,4,4,4,4,14,34,34,1551,32369,1551,74907045041,3349,359553816196801,775,2157322897180807]),(32,[4,4,26,4,6,74,4,6,46,3778,4,4,4,4,6,62,502,5647,373489,523,97361859499,1801,21614332808779,521,1123945306056509]),(17,[4,4,4,6,14,34,86,1382,4,4,4,4,6,6,6,6,46,1642,5397,24472369,2579,2076733260277033])] block540 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block548 : Covered 548 := advance
  [(63,[4,22,202,4,14,22,1042,4,4,4,4,14,4,18058,517,18059,519,252827,777,2022617,523,162282652379,521,360592053586139]),(4,[4,6,4,6,6,6,62,74,4,4,4,4,4,4,6,346,4,4,10,74,802,523,296741,1299,9856549057,527,610494935492467,775,3662969612954803]),(17,[4,6,10,926,4,4,4,6,586,4,4,4,74,4,4,4,4,4,4,4,34,74,787,80513,779,23831849,4877,167585562169,779,2327763458527411]),(20,[4,6,14,22,22,4622,4,4,4,14,38,62,11138,525,91843949,517,183687899,527,2157322897181299])] block544 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block552 : Covered 552 := advance
  [(44,[4,6,34,362,22166,4,6,314,9242,777,4352983,781,890682769694119]),(72,[4,10,10,22,46,1018,4,6,6,3134,3386,3339,47752759,2831,307472852287151]),(126,[4,4,6,358,4,4,4,6,10,74,4,4,6,6,34,62,386,527,3661597,5903,16257490681,523,34921089982789]),(3,[4,4,7354,4,4,4,22,158,362,4,6,106,1618,5385,257263,1551,323717120057,521,4761231401798357])] block548 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block556 : Covered 556 := advance
  [(51,[4,4,6,10,22,214,2638,4,6,10,82,13834,1547,8507911,529,792493022087581]),(104,[4,4,6,22,122,4,4,4,34,386,779,26249,4,6,26,34,706,779,468079,527,98931748862893]),(20,[4,4,6,58,1318,4,6,6,22,4,6,4414,9358,777,61959319,523,12267945163,1293,2813432400121117]),(16,[4,6,626,3326,3814,4,4,10,22,5186,1803,570461,781,3397539300701479])] block552 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block560 : Covered 560 := advance
  [(37,[4,4,122,4,4,4,4,4,6,5722,775,17167,519,68669,517,137339,2821,274679,4,4,4,38,4,10,4,4,4,4,6,10,10,26,5905,15601,519,156011,779,23713673,523,1589330108575949]),(49,[4,4,6,14,358,4,6382,4,6,6,10,14,4,14,2458,1287,17207,525,10840411,519,69183503003,525,1040243151153109]),(61,[4,10,38,4,14,22,458,521,35267,4,10,22,178,20666,4363,101160071,2827,677846322551831]),(28,[4,4,6,14,4,4,4,14,878,10862,4,4,14,22,1454,1801,111959,2821,223919,783,29896702923977,2571,2511323045614069])] block556 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block564 : Covered 564 := advance
  [(56,[4,26,4,6,5534,519,16603,4,4,46,4,4,4,6,6,46,58,934,525,5606803,519,22427213,521,2063303597,1289,890682770145767]),(91,[4,358,4,4,4,4,4,4,6,6,10,278,982,6602,2841,648835053121,1799,232282949017319]),(41,[4,6,74,1822,4,14,4,22,38,74,1289,15467,4,4,6,10,1306,1547,39181,521,8484175379,779,1715856596999719]),(56,[4,6,10,10,298,4,14,1954,1799,13679,4,6,6,6,6,6,6,10,898,3347,3273211,783,1000704560562151])] block560 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block568 : Covered 568 := advance
  [(92,[4,4,6,58,4,4,4,6,10,26,46,58,4,4,10,4,4,17378,519,34757,521,695141,2835,723308113321,523,251711223435709]),(20,[4,38,5218,4,4,166,478,521,79349,4,4,4,10,10,10,1082,783,541001,1803,4255956706696559]),(7,[4,4,4,14,14,4,4,4,4,26,1762,1287,22907,4,4,4,6,14,202,11758,1295,99754873,779,18280679006489,781,7166026170543689]),(18,[4,4,4,4,4,4,4,86,2186,12262,4,6,46,1942,777,133999,791,4942326821776769])] block564 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block572 : Covered 572 := advance
  [(12,[4,4,4,6,6,22,4,4,10,4,4,4,4,38,386,521,14669,517,29339,2821,58679,521,1173581,4,4,14,4,6,10,86,382,779,246391,521,6898949,5905,6412408569364249]),(4,[4,4,10,14,4,46,4,6,10,34,34,58,58,218,3494,787,1388463591811,519,63869325223307,523,8941705531262981]),(82,[4,4,6,22,22,34,7234,4,6,14,226,2246,779,5329759,529,475851692271253]),(14,[4,10,10,14,214,4,6,4,4,4,4,10,34,226,1545,19211,777,153689,4,4,4,6,14,62,74,1295,192697,777,177692455399,2829,6654582454692551])] block568 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block576 : Covered 576 := advance
  [(14,[4,4,4,4,10,58,1318,4,4,26,34,4,4,4,6,4,4,4,4,4,13306,781,212897,1803,5109529,521,2258411819,2821,4516823639,785,6905681325194321]),(14,[4,4,4,4,4,4,94,214,4,6,4,34,866,519,14723,775,88339,4,4,6,6,14002,523,252037,789,7166026170543809]),(83,[4,6,14,802,4,4,4,4,82,158,779,25913,517,51827,4,4,4,6,74,1382,1805,613609,1293,535601092775407]),(196,[4,4,34,914,4,6,10,26,118,166,262,2575,250187731,1801,3887416964279,2821,7774833928559])] block572 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block580 : Covered 580 := advance
  [(6,[4,6,14,26,1622,1838,4,26,1082,3754,521,26401883,783,10743948315198463]),(7,[4,38,58,982,1966,4,6,10,4,6,6,6,74,674,781,673327,521,20199811,525,10743948315198467]),(23,[4,26,3662,19438,4,6,6,46,4,4,4,4,4,4,4,4,4,6,6,14,3865,32257,1547,13354399,1291,6178849573158887]),(5,[4,10,7166,4,4,4,6,58,4,10,14,26,38,1547,17291,4,6,22,38,46,523,28843,5391,347112121849,5897,12437027325849671])] block576 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block584 : Covered 584 := advance
  [(16,[4,6,10,3826,4,6,34,4702,521,239803,4,6,6,6,23194,779,626239,1805,8618485338726631]),(54,[4,22,38,118,446,22238,4,62,1138,7431,35279,1551,2157322897566827]),(33,[4,6,38,4,4,4,4,4,4,5458,11482,4,4,6,6,2402,523,43237,783,10838436012689,517,21676872025379,1797,43353744050759,1289,4942326821786527]),(14,[4,4,4,4,10,214,5926,4,4,4,2974,4,6,6,3814,1289,34327,779,408353993,785,10357196663577041])] block580 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block588 : Covered 588 := advance
  [(43,[4,14,4,554,7858,519,2176667,4,4,4,6,10,4,14,4,4,62,1154,521,71549,1287,1001687,3341,120202441,521,3662969613018059]),(3,[4,6,4,4,4,6,454,8258,1805,22494793,4,6,10,22,86,17378,3085,123296911,521,16641230942906539]),(24,[4,4,4,6,334,4,4,4,4,4,4,4,6,10,14,26,118,4,6,6,10,4306,523,193771,5915,1997484478081,1805,8005917788148649]),(68,[4,6,6,1382,4,4,6,122,382,4,62,4,4,10,22,134,523,14741,1287,913943,1293,127780198717,779,1589330111642047])] block584 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block592 : Covered 592 := advance
  [(43,[4,4,4,166,982,4,22,12434,4,6,4,6,22,482,521,15907,775,95443,521,13054120883,781,4255956706759193]),(76,[4,4,214,4,4,14,38,62,523,16493,4,4,6,22,22,4,4,4,4,6,6,6,6,10,38,4373,123121,525,178771693,779,1261950095973773]),(61,[4,6,6,202,4,4,4,6,10,10,14,38,74,4,6,10,10,14,14,118,527,433651,2837,1280397942601,779,2327763459648619]),(3,[4,4,4,4,4,4,4,4,4,4,4,62,4,4,4,4,4,10,82,82,1801,16811,777,134489,517,268979,4,4,4,4,4,4,4,6,6,2102,777,18919,783,1210817,795,10338523874440193,517,20677047748880387])] block588 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block596 : Covered 596 := advance
  [(13,[4,622,4,6,6,10,58,94,4,10,14,22,4,14,4,94,386,1287,18143,519,254003,1803,195582311,783,23992082090371,519,14923075060210763]),(56,[4,5578,4,38,778,1287,14783,4,4,4,4,4,10,26,4,10,22,334,2825,18371,523,4776461,777,38211689,1289,3150919596760487]),(92,[4,4,6,14,22894,4,4,4,4,4,4,74,202,7166,785,428469473,517,856938947,525,823987930609957]),(23,[4,6,4,4,4,4,74,122,394,998,4,86,12622,519,542747,787,1926707310010193,775,11560243860061159])] block592 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block600 : Covered 600 := advance
  [(36,[4,4,82,4,46,218,794,1801,1990559,4,4,6,6,10,10,4,4,6,6,38,74,3341,25309,527,22778101,779,7435949247547277]),(49,[4,6,4,4,4,4,6,6,878,4,4,4,4,14,178,818,6158,523,1569101507,777,12552812057,1297,793538566995313,775,4761231401971879]),(144,[4,4,334,526,4,6,4,6,10,10,302,10174,3085,115220551,519,691323307,523,121454443866989]),(3,[4,9026,4,4,4,14,14,14,1006,783,1380233,4,4,4,6,10,10,14,34,62,4883,2213401,521,27574512158560259])] block596 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block604 : Covered 604 := advance
  [(73,[4,4,4,10,1858,4,10,4,6,14,34,4,4,6,14,4,4,14,6914,521,96797,1547,8130949,523,5805497587,1799,58054975871,781,2157322903366361]),(6,[4,6,58,482,4,4,4,6,26,146,1805,22777,4,4,4,6,10,4,26,158,226,1289,232103,5389,27852361,781,26602645559925199]),(1,[4,6,6,22,4,4,6,10,10,4,4,10,22,122,2571,13421,1805,4026301,4,6,6,10,838,2194,4365,41367871,781,32978781074283859]),(7,[4,10,4,6,1018,4,122,202,519,12323,4,4,4,26,46,4,6,10,2042,777,30631,781,73269353,2827,2757451215856027,1799,27574512158560271])] block600 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block608 : Covered 608 := advance
  [(6,[4,26,38,4,14,4,4,10,3442,521,34421,4,6,14,14,38,4,4,11138,519,22277,525,124439323,521,59966563117763,521,29623482180174923]),(3,[4,6,4,10,4,4,6,38,358,523,40813,4,4,6,4,6,6,6,8114,10618,781,1163085103,521,13957021237,521,5696279077456811,519,34177674464740867]),(16,[4,6,118,622,4,14,38,178,4,4,4,4,6,698,1018,1807,8526769,523,201862729307,779,22223875320324859]),(3,[4,262,446,4,4,4,4,6,34,86,2831,35089,4,4,6,4,6,334,2978,521,1491979,1545,17903749,523,36704653322667587])] block604 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block612 : Covered 612 := advance
  [(73,[4,4,4,22,4,4,6,10,10,4,6,106,274,694,14642,525,110674500043,525,33202350012901,779,2921806801135289]),(67,[4,26,4,4,14,166,298,523,346277,4,4,4,6,6,10,4,4,4,10,10,11734,1549,1173401,2831,422424361,521,3803171851803923]),(61,[4,4,4,4,4,6,6,5158,16634,4,4,4,194,2062,779,800057,3605,4942326822897889]),(17,[4,4,4,4,146,202,4,6,6,6,4,14,14,4,4534,18134,519,41109779,1289,4028758343,523,217552950523,781,12832143233648633,517,25664286467297267])] block608 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block616 : Covered 616 := advance
  [(16,[4,14,106,8678,4,6,6,166,2126,10786,1293,8564741947,2571,27574512158560487]),(56,[4,6,1514,4,4,62,7858,4,4,4,4,6,62,86,94,1549,751813,519,3007253,523,1465121632589,1545,6654582455219239]),(33,[4,94,958,4,4,4,4,10,1042,781,41681,4,6,94,4,4,4,4,10,758,779,15161,517,30323,1289,8551087,1291,16048070440403423]),(48,[4,38,38,74,454,20686,4,34,9026,1287,153443,1295,9624061385490023])] block612 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block620 : Covered 620 := advance
  [(16,[4,4,4,4,4,6,6,10,9866,4,134,4,4,14,14,34,158,254,525,16714979,4357,33429959,519,4479614507,1813,31821031242764641]),(38,[4,4,4,4,4,4,4,6,6,14,14,4,14,4,4,4,4,1514,779,12113,1287,169583,4,4,6,326,1594,523,1558933,3351,3730768765059169,519,14923075060236677]),(1,[4,4,4,4,4,4,4,4,4,6,4,4,6,6,10,22,38,4,6,14,14,386,4,4,6,6,34,58,525,17749,2829,1007113759,1553,37887619613581,1303,58195383726460417]),(12,[4,26,3554,4,4,6,10,4478,523,134341,4,4,4,4,4,10,10,10,10,14,94,527,411251,777,3290009,517,6580019,4363,40841012493194759])] block616 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block624 : Covered 624 := advance
  [(7,[4,4,4,4,4,6,794,4,4,6,20158,4,4,4,6,10,14,4,4,4,14,466,779,13049,2831,10961161,523,1325730500629,3601,50526240839972449]),(6,[4,4,26,4,4,158,4,4,122,218,521,26597,1287,4202327,4,4,4,4,6,22,26,4,4,9038,519,18077,1809,124080529,1287,1042853914381967,1287,27114201773931143,1285,54228403547862287]),(29,[4,4,4,4,6,6,6,6,14,4,6,22,4,4,4,4,4,278,746,4,34,1466,519,24923,785,41349848993,521,2729090033539,4373,24758304784265809]),(18,[4,4,482,19814,4,4,6,10,10,194,4,4,6,10,4562,2827,136861,527,3982655101,523,38035742178525149])] block620 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block628 : Covered 628 := advance
  [(33,[4,82,4,4,17378,519,34757,4,766,2018,20918,521,8083698347,2825,23039138482627679]),(91,[4,4,4,4,4,14,14,4,4,34,634,521,21557,521,2112587,4,226,4,4,6,94,1306,523,368293,519,83234219,781,2813432464232849]),(23,[4,26,74,94,202,4,4,4,34,4,6,1678,22658,1289,57030187,779,7756105433,1293,35419139655813863]),(32,[4,4,4,4,4,4178,4,26,158,9586,4,6,13474,775,40423,523,397957239707,783,26602645559933537])] block624 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block632 : Covered 632 := advance
  [(13,[4,4,4,14,34,4,4,4,4,6,10,2098,3599,251761,4,6,106,4,6,4,422,562,1287,118583,519,711499,777,226256683,783,54228403547862377]),(83,[4,4,34,4,6,6,4,6,74,3446,521,382507,1289,6885127,4,94,4,4,4,6,94,178,1293,100393,1287,9436943,523,4418269471179749]),(7,[4,6,4,22,46,802,521,202907,4,6,502,514,4,6,4,6,38,446,777,25423,519,152539,1547,59038999639,777,71876557798503439]),(5,[4,6,4,4,4,10,4,6,6,6,17086,523,461323,1547,18452921,4,6,10,46,4,4,34,38,1618,523,1045229,779,721208011,521,79850366709300787])] block628 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block636 : Covered 636 := advance
  [(6,[4,10,4,4,4,6,6,26,62,1295,29017,4,4,4,4,22,818,779,35993,517,71987,4,4,10,10,14,86,254,527,3822701,1803,79850366709300791]),(4,[4,4,4,4,4,6,10,194,6218,1809,72377521,4,4,122,4,6,6,6,4,134,694,519,46499,523,2510947,521,612671069,519,88687226325279899]),(37,[4,4,146,4,6,166,6542,4,6,6,6,10,26,34,38,106,2835,60087691,523,97880324955979,521,28581054887145869]),(17,[4,4,4,6,38,4,4,4,4,4,6,26,82,4,6,478,4,4,4,10,62,2906,2825,450431,1285,900863,1285,1801727,777,2583676519,1807,33050390031049,519,132201560124197,1293,60283911416633833])] block632 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block640 : Covered 640 := advance
  [(37,[4,34,34,4,4,4,10,10,10,26,783,13001,4,22,3902,519,42923,4,4,106,898,521,95189,1293,30703043607682367]),(7,[4,6,6,62,334,4,4,6,5638,521,33829,4,6,38,166,6158,523,29133499,1295,91840127431009807]),(3,[4,4,4,4,4,4,4,4,4,4,4,4,4,10,94,334,4,34,4,6,22,4,4,4,4,6,14,22,82,5137,151537,521,10001443,1799,340049063,801,54662043555573761,517,109324087111147523]),(13,[4,4,4,4,10,14,22,22,346,4,6,6,6,6,6,10,34,4,4,6,14,26,302,3597,164893,787,6811729831,789,79850366709300881])] block636 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block644 : Covered 644 := advance
  [(43,[4,4,6,1418,10862,4,4,4,4,14,1486,14866,783,618544529,1293,28581054887187493]),(68,[4,10,4,6,758,4,6,6,4,4,4,10,14,622,523,43541,517,87083,4,4,6,34,34,194,525,336397,779,527300279119,777,1199080834716607,2823,11990808347166071]),(48,[4,4,4,4,10,14,22,4,4,4,4,6,26,134,5391,41809,4,4,4,4,10,14,14,22,4622,787,99650321,785,12832143233722121,517,25664286467444243]),(118,[4,6,1486,4,4,4,206,298,779,122777,4,4,278,13138,1287,1826183,1285,3652367,779,1999086064362823])] block640 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block648 : Covered 648 := advance
  [(29,[4,4,4,10,86,4,4,6,14,82,146,1486,4,4,6,10,58,194,2829,168781,1553,31528141597597,1549,54228403547866841]),(33,[4,4,4,4,6,6,262,4,4,4,6,6,6,13142,1295,1419337,4,4,4,6,10,86,706,2831,1821481,1811,48769012012421809]),(87,[4,6,118,7438,4,6,10,86,778,21694,3853,5443133071,779,7166026209431347]),(20,[4,4,6,10,10,4,6,6,4,6,6,6,6,1906,525,154387,777,2778967,4,6,4,4,6,22,4,26,9634,1287,125243,523,16532077,775,99192463,1551,82695774397716301])] block644 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block652 : Covered 652 := advance
  [(7,[4,6,26,4,14,142,2258,521,1122227,4,14,62,202,4,4,4,4,6,34,86,2831,35089,523,1538091227,779,134634825265397263]),(24,[4,4,6,6,6,22,34,1082,4,4,4,6,6,278,4,4,4,6,6,14,2798,1295,705097,1295,7056610777,531,77100783387489973]),(13,[4,6,6,6,14,94,4,6,10,14,14,14,14,302,4,4,4,4,4,22,3446,783,606497,531,6596582815411,527,117194890298591827]),(16,[4,10,10,10,4,6,6,6,10,454,781,61291,4,4,6,6,10,10,14,134,4,6,6,6,626,779,16903,2579,7134756301,3341,109324087111147751])] block648 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block656 : Covered 656 := advance
  [(37,[4,4,4,6,202,302,4,4,4,6,26,34,346,4,4,6,6,6,10,26,46,1553,161461,1297,148155321913,5903,54228403547883913]),(29,[4,4,6,6,10,4,6,3578,4,6,22,26,46,4,4,4,4,4,4,6,20338,10001,1952449,781,38529628567,777,413577033038179,1549,74443865946872221]),(12,[4,4,6,6,46,314,4,4,4,4,4,218,4,14,3398,4,14,26,142,521,12923,1801,307386479,783,1072164038753,527,139377036381734989]),(33,[4,4,14,26,358,1545,32579,4,14,4,26,2554,519,33203,519,464843,4,662,6922,1287,2291183,1289,69395901032409503])] block652 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block660 : Covered 660 := advance
  [(54,[4,14,2362,4,6,6,6,22,1294,4,4,4,4,4,4,62,5422,519,168083,781,5378657,783,2067114700927,521,34177674465127019]),(61,[4,4,4,4,4,10,14,26,4,4,4,4,4,6,10,4,4,562,622,22574,523,3945528869,2833,1893853857121,1555,27574512159681761]),(145,[4,10,22,26,38,4,4,4,58,146,779,16937,4,4,4,6,10,4,4,58,394,521,22853,3341,2742361,2575,1261974995542691]),(4,[4,4,4,4,4,4,4,4,4,4,4,4,6,6,454,4,10,10,14,14,22,1805,26951,4,4,4,4,6,6,10,34,158,2835,966961,1311,54519537823921153,519,218078151295684613])] block656 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block664 : Covered 664 := advance
  [(33,[4,4,4,6,4,4,6,1642,4,662,1006,519,332987,4,4,194,5414,521,1050317,525,3445657266571909,1291,82695774397725817]),(44,[4,6,10,4,4,6,6,706,4,4,6,58,194,777,16879,4,4,10,214,4226,523,4521821,2823,152647633319,525,1939846124217853,777,58195383726535591]),(20,[4,4,4,4,382,4258,4,4,4,22,1094,4,4,4,6,6,14,1766,1295,445033,1549,21422108489,781,69688518190867769,517,139377036381735539]),(3,[4,10762,4,4,6,22,4,4,4,4,38,82,818,4,6,6,10,794,523,35731,783,91074317129,517,182148634259,523,24043619722189,519,258757435450198019])] block660 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block668 : Covered 668 := advance
  [(4,[4,4,6,10,14,3166,4,6,6,86,13346,4,4,4,18838,777,75353,781,389190860407,1551,258757435450198021]),(43,[4,4,10,14,22,46,74,4,4,4,6,3394,4,4,6,6,10,62,466,1551,1300141,777,13238035663,519,52952142653,785,69395901032462621]),(14,[4,14,46,11402,4,6,10,26,142,206,4,6,12526,519,37579,3087,107177938531,1291,196748899676004383]),(51,[4,6,6,6,10,26,478,16586,4,6,1142,4714,521,8075083,3091,56177664191675911])] block664 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block672 : Covered 672 := advance
  [(16,[4,22,158,4,6,10,466,4,106,118,118,4,6,10,14,22,38,781,43891,1291,16195164527,2827,113204200043731,2825,196748899676004479]),(1,[4,6,4,10,10,2362,2569,59051,4,358,4,6,22,26,4,4,6,10,122,1706,525,3121981,2571,2678659699,519,958960172243,3337,339765342786728359]),(4,[4,4,14,4,4,4,4,4,4,6,6,10,14,1858,11974,4,10,20222,4359,101111,3355,11337411384492481,777,317447518765789469]),(63,[4,6,10,4,4,15506,519,31013,4,4,4,4,6,6,62,94,1809,209809,4,10,14,38,326,1803,216791,2573,42318512748808411])] block668 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block676 : Covered 676 := advance
  [(4,[4,14,4,14,194,11654,4,4,14,254,4,6,6,10,14,74,74,3087,862471,523,3066946877,523,24268953056194883,519,339765342786728363]),(88,[4,4,6,6,14,58,74,4,6,6,6,14,4,4,4,4,6,22,4,6,10,14,3274,523,343771,3343,181511089,781,68611191643,529,18552191775500629]),(35,[4,4,6,6,11686,4,4,4,4,6,6,6,2386,1297,515377,4,4,6,122,3166,523,1158757,3599,125619132795513373]),(37,[4,3398,4,4,4,6,4714,2827,56569,4,4,4,4,4,4,4474,8818,785,631227713,1289,121335513847776407])] block672 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block680 : Covered 680 := advance
  [(7,[4,6,38,4,22,2582,1287,28403,4,4,6,6,4,4,4,4,4,202,4,6,262,2374,777,932983,783,3015401057,523,108554438053,779,351492974258206927]),(1,[4,4,6,22,5294,777,174703,4,4,14,142,2426,4,26,4,4,26,34,46,779,20333,519,528659,525,1274831573597,1287,445433800804233383]),(56,[4,6,22,26,34,134,4,4,10,11002,4,4,4,6,4,4,6,6,6,6,166,1295,26893,1291,645433,523,71010538661,2831,69395901032926183]),(1,[4,4,4,4,4,4,4,4,4,10,4,4,6,6898,1545,41389,4,6,4,482,4,10,4,4,6,4,22,38,62,1801,12959,521,155509,519,1555091,1287,749553863,775,4497323179,1561,476517655182415361])] block676 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block684 : Covered 684 := advance
  [(56,[4,6,58,1006,3574,4,4,58,4,4,10,14,14,106,158,783,4103261,521,475978277,781,74443865947394479]),(13,[4,4058,4,4,4,10,4,4,4,4,6,6,22,46,1297,36433,779,1457321,4,4,4,4,6,10,4,14,4,166,206,519,17099,519,239387,1807,57452881,521,339765342786728459]),(33,[4,4,4,6,14,26,26,58,4,4,14,122,4,6,6,4,4,4,4,4,4,4,4,10,10954,521,109541,517,219083,781,7010657,521,126191827,523,215535640517,2579,177465149261201257]),(49,[4,398,4,10,274,4,6,6,6,5114,779,138079,4,4,458,3062,521,1402397,2827,265288958247311,519,105585005382429779])] block680 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block688 : Covered 688 := advance
  [(111,[4,38,46,46,1954,3398,4,4,4,6,6,14,46,62,2577,359353,527,11990809023981539]),(6,[4,3998,4,10,4,4,4,6,4,6,14,14,226,2571,33223,1291,797353,4,4,4,6,362,7118,1293,15460297,521,123273141938411,519,492846021469767179]),(14,[4,6,22,26,262,4,6,10,34,94,106,4,6,626,2902,521,2724979,783,3461840571391,781,389103956543205619]),(71,[4,4,6,14,14,22,326,698,4,134,2066,2206,521,152679467,4883,56177664196133173])] block684 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block692 : Covered 692 := advance
  [(13,[4,4,6,86,4874,4,4,6,6,10,1046,4,10,22,4,10,6614,2823,33071,521,3637811,527,342463527541,1549,430645146174587173]),(1,[4,4,4,4,4,4,4,4,4,4,4,4,22,302,542,4,10,362,4,6,6,22,2018,779,199783,3337,361607231,801,666708477940781057]),(107,[4,4,6,6,6,218,634,22874,4,4,122,3314,521,404309,531,17255797900514893]),(1,[4,4,4,4,4,4,10,14,14,106,1654,7142,4,26,22342,1287,290447,795,712827068077888961])] block688 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block696 : Covered 696 := advance
  [(53,[4,4,6,10,14,4,4,4,10,10,62,226,362,2554,3694,789,299093173323401,2573,125619132795828421]),(16,[4,4,4,4,554,6434,521,3564437,4,4,4,4,4,4,4,34,38,58,4,10,10,14,14,22,1805,26951,1303,32313602177,521,460719196811917397]),(20,[4,454,4,6,142,146,146,4178,4,4,58,3334,521,193373,527,917042776444339,519,416337420505729907]),(4,[4,4,86,178,1894,4,4,4,6,6,6,7666,4,4,4,4,4,38,202,783,61409,1297,50842230553,525,737043343444141829])] block692 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block700 : Covered 700 := advance
  [(33,[4,4,10,26,9134,4,14,14,14,22,4,6,4486,4754,1289,31989667,1293,241394027183,525,286636095757637861]),(1,[4,358,4,4,6,10,46,4,6,5722,775,17167,3341,23690461,4,6,4,4,758,22574,521,17111093,775,102666559,521,870734084093744243]),(35,[4,4,4,10,10,4,4,14,22,4,206,334,519,34403,4,6,14,34,4,4,4,6,6,6,1754,1295,189433,523,135255163,525,1433180478788213,781,286636095757642601]),(92,[4,4,4,4,4,4,4,4,6,6,10,10,34,1813,122401,4,4,10,26,26,46,4,4,6,6,14,4258,525,536509,527,41708209661,779,40841012565728489])] block696 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block704 : Covered 704 := advance
  [(54,[4,6,46,82,4,38,134,278,4,26,214,4,4,4,6,6,6,14,38,5649,28729,1801,79924079,523,28284652013627,779,160034561093101567]),(3,[4,6,46,4,4,6,10,4,4,6,14,34,62,74,4,4,58,86,4,4,38,362,521,13757,523,68619917,529,112393659972973,523,6743619598378381,521,930619504576216579]),(31,[4,7594,4,14,14,4,4,4,4,4,1678,781,26849,521,2631203,4,62,422,2878,1801,18824999,521,376148998849794419]),(3,[4,4,4,4,4,6,6,106,4,4,4,4,4,6,34,2138,4881,1744609,4,6,6,4,4,4,4,4,4,34,3814,785,2074817,777,37346707,2581,994532043192721633])] block700 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block708 : Covered 708 := advance
  [(41,[4,4,10,10,58,778,4,6,4,6,4,4,4,4,10,26,34,783,17681,775,106087,4,4,6,10,13306,523,399181,521,254087488483,527,286636095757672301]),(34,[4,6,314,2906,4,4,6,10,22,386,4,4,4,4,6,14,12842,1295,2157457,3599,274816872661,4363,376148998849799887]),(1,[4,4,6,2906,4,4,4,118,4,6,6,26,4,6,14,26,4,4,4,4,4,4,214,326,519,34883,781,1116257,523,609476323,779,142617459583,779,67315440923177,523,1173712027936514173]),(12,[4,4,10,74,4,10,4,4,4,4,6,6,4,14,14,106,194,523,503819,4,6,94,11126,777,1568767,1297,113813945448913,519,1138139454489131,779,842223196321956941])] block704 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block712 : Covered 712 := advance
  [(5,[4,6,6,94,1726,4,6,15454,4,4,4,4,6,4,4,4,4,4,6,14086,1807,676129,2829,32454193,521,1504641295867,2829,1098535600829904967]),(3,[4,6,34,1042,10774,4,4,4,11302,4,6,34,1838,777,93739,779,4237752713,525,1213166700730163203]),(88,[4,4,38,82,562,706,1646,4,4,14,19486,519,136403,1285,272807,529,69395901076507469]),(83,[4,4,118,1642,4,4,6,14,178,4,674,4,122,1438,1799,87719,1287,59122607,525,442000609933,523,85640270178178349])] block708 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block716 : Covered 716 := advance
  [(16,[4,4,4,6,6,6,14,14,74,4,4,4,6,4,4,4,4,4,922,781,14753,1291,354073,4,4,6,6,34,62,662,1807,6279733,1303,870734084093744473]),(33,[4,22,1202,4,4,6,10,58,142,4,4,4,4,4,4,4,4,6,58,4,6,10,934,521,14011,1811,78013249,519,312052997,1551,38551027249381,1289,509721682291315583]),(18,[4,14,38,38,106,118,4,4,4,4,542,4,6,10,4,4,14,14,4322,523,423557,3849,12706711,781,55096298897,1295,870734084093744627]),(65,[4,194,4,10,3446,3335,17231,4,6,4,6,4,4,6,10,4,4,4,4,10,758,1678,779,6359621,517,12719243,1285,25438487,2571,1526309221,775,9157855327,775,54947131963,521,183678041985763883])] block712 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block720 : Covered 720 := advance
  [(5,[4,10,26,466,4,4,4,4,6,614,2573,14737,4,4,6,8546,775,25639,4,4,4,26,1202,521,31253,517,62507,519,3205233947,2829,1430764284784482311]),(99,[4,10,194,922,4,4,4,6382,4,4,6,6,34,17258,525,5280949,779,134812066073,523,60283911585863411]),(60,[4,4,4,4,4,4,4,4,62,1346,4,6,358,4,1514,4,4,4,4,74,94,779,13913,517,27827,4871,42130079,1289,45247704847,791,241664733753078017]),(3,[4,4,4,4,10,4,6,4,6,46,454,1545,31327,1287,187963,4,4,4,6,22574,1287,67723,4,4,6,4,4,6,10,10,10,46,1807,34501,521,414013,521,112152809597,783,1686446284022472881])] block716 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block724 : Covered 724 := advance
  [(33,[4,4,22,74,202,898,4,14,58,118,4,34,21446,1287,364583,1803,8733221183,527,644757755612567477]),(51,[4,34,7094,15178,4,10,14,14,14,4,6,6,6,6,10,22,26,3089,115831,525,397300331,523,363616502537831483]),(36,[4,4,4,142,166,214,4,4,6,6,1046,4,6,4,4,4,4,6,10,94,194,2833,1094161,775,6564967,525,123605198677,783,623515053047848217]),(6,[4,6,4,6,10,18566,521,278491,4,4,14,26,1294,4,4,4,4,4,4,6,10,14,1318,2829,276781,779,4428497,525,1042946471477,521,1742707234728607243])] block720 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block728 : Covered 728 := advance
  [(67,[4,4,4,86,9518,4,4,94,134,4,4,4,4,4,4,4,6,6,6,58,226,2837,2831329,519,11325317,523,142653692933,781,233537790085842569]),(7,[4,4,4,10,26,118,2126,4,6,6,86,194,779,75079,4,4,10,22,6686,523,735461,1555,1800805246224619961]),(173,[4,4,626,4282,4,4,14,22,254,4,4,4,14,1954,1291,54713,525,2140153709,523,5736750501893189]),(88,[4,6,22142,4,4,4,4,1514,779,12113,4,6,10,22,22,82,2098,783,156122671,1547,125619132839606599])] block724 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block732 : Covered 732 := advance
  [(4,[4,10,82,274,4,4,4,14,46,94,779,30269,517,60539,4,38,178,178,4282,2827,644436719,525,2191391358036657971]),(18,[4,4,4,4,4,4,4,118,4,4,4,6,662,20198,4,22,26,46,718,2571,2361503,5903,189455016523369,787,1430764284784482689]),(214,[4,4,6,4,4,4,4,6,4,4,4,4,6,17354,1293,416497,4,4,4,6,6,22,15046,1807,5958217,1807,119115816280753,521,1429389795369037]),(20,[4,6,10,718,1286,4,6,10,7274,777,109111,4,4,4,6,6,14,26,34,34,1295,473383,519,1893533,783,1430764284784482931])] block728 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block736 : Covered 736 := advance
  [(1,[4,6,10,14,878,4,6,4,6,10,10,106,118,4,4,4,4,4,4,4,6,14,7894,2573,663097,779,10609553,527,4976410834651,519,29858465007907,1805,2752651889078946331]),(16,[4,14,2594,4,86,4,14,13798,519,96587,519,8306483,4,6,6,1306,1966,1291,11554183,1291,1742707234728607463]),(36,[4,4,4,58,358,4,4,4,4,4,4,4,6,6,358,586,842,1762,783,350147605447,783,22409446748609,781,930619504576234553]),(7,[4,4,14,4,4,4,4,4,6,22,46,586,4,34,7478,4,6,4,86,382,519,16427,519,98563,521,12529919939,2581,89167721775180577,777,2496696209705056157])] block732 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block740 : Covered 740 := advance
  [(22,[4,4,6,6,6,10,10,10,22,1774,4,106,214,386,10954,1291,11989185863,535,1579209567281428501]),(24,[4,4,4,4,10,4,6,6,482,6122,779,13278619,4,4,4,6,6,14,4,6,6,4,4,14,14,1618,521,79283,1285,158567,777,2854207,779,359630083,519,1438520333,783,1528125074052810161]),(61,[4,10,26,4,6,166,4358,1545,1085143,4,4,4,4,6,6,34,4,6,86,10342,1545,1334119,1297,3265923313,1803,460719196813038671]),(12,[4,4,4,4,514,4,38,4,4,10,1942,777,19421,4,6,6,158,4,4,6,14,118,226,525,560029,1547,796361239,521,587713001659523,781,2416675862823958577])] block736 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block744 : Covered 744 := advance
  [(67,[4,4,4,4,1366,17558,4,4,4,10,22,82,781,18041,4,4,6,4,19378,517,19379,521,232549,785,402495304427280209]),(3,[4,4,4,4,4,4,4,6,6,4,6,6,2102,777,18919,4,10,106,4,10,38,1966,3202,523,299018771,1801,158479948631,4375,3454021034668672129]),(36,[4,4,4,14,262,4,6,10,14,278,7666,4,6,362,2722,1545,1478047,527,165371687667691,781,1213166700730181177]),(5,[4,4,14,34,4,46,146,4,6,6,19438,777,174943,4,6,22,34,202,218,781,12352099,1291,7256346711488807,523,3454021034668672133])] block740 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block748 : Covered 748 := advance
  [(33,[4,6,10826,4,6,22,9634,521,317923,4,6,94,178,11042,779,138566059,779,1430764284784492447]),(23,[4,6,4,4,4,4,10,22,4,10,14,14,218,523,53411,4,4,4,14,46,4,4,4,6,22,4,14,22,278,1289,21407,1805,5651449,1293,7279066313,785,342128345542405841,1287,2052770073254435047]),(139,[4,4,4,4,4,4,6,4,4,4,6,6,58,118,4,4,10,26,74,478,1502,527,1726684181,1809,212713677625753,1297,40841026104144577]),(54,[4,4,6,10,10,4,4,6,22,4,6,10,62,4,6,6,10,26,206,4,4,4,6,26,1138,777,44383,519,177533,3087,21394501831,1547,19896886702831,523,2626389044773693,2573,787916713432107901])] block744 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block752 : Covered 752 := advance
  [(18,[4,4,6,6,6,34,34,4,22,146,1982,521,1591547,4,6,2138,16726,521,53640283,1299,2664600634797244813]),(7,[4,278,4,4,10,14,38,554,523,368411,1285,736823,4,6,26,34,82,4,6,10,10,26,362,781,352951,525,19188534067,1801,3930517799844061199]),(16,[4,10,26,4,6,6,10,14,314,4,6,14,2326,777,48847,4,4,4,6,22,58,1262,2575,4830937,529,23340463274093491,2825,3034260225632153831]),(67,[4,4,4,10,58,15586,4,4,4,34,478,521,16253,517,32507,4,74,4,4,13406,519,26813,519,1984163,785,583064907332243081])] block748 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block756 : Covered 756 := advance
  [(1,[4,6,6,22,11054,4,6,10,14,9998,779,1049791,4,4,194,23558,521,4570253,2831,5250464693454186559]),(1,[4,4,4,4,4,10,34,18674,4,14,4594,1799,32159,4,6,6,10,4,4,4,6,14,878,777,18439,519,73757,523,6638131,1813,5421564354456374561]),(16,[4,4,6,14,14,14,58,82,298,394,4,4,4,6,6,6,4,4,34,3274,521,111317,1295,24044473,535,3454021034668672357]),(12,[4,4,14,1186,4,4,38,2362,1799,44879,3333,89759,4,4,4,4,6,6,10,26,4,166,3506,1799,290999,1811,2723750641,525,4059364745374757477])] block752 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block760 : Covered 760 := advance
  [(68,[4,6,10,134,326,4,4,4,14,58,794,781,644729,4,4,6,4,6,118,1486,777,263023,521,3156277,1551,666708477943868791]),(1,[4,10,4,26,22894,1287,297623,4,334,4,22,58,58,1289,18503,4,4,4,4,4,38,38,58,521,20939,3333,41879,777,335033,521,2070504610067,521,6162297935619707411]),(82,[4,4,14,26,146,4502,4,4,6,4,4,6,10,10,262,4,10,3158,7431,15791,1551,620586301,521,7447035613,527,445433800824739637]),(172,[4,4,6,10,14,26,4,10,22,1138,1966,4,4,4,82,362,779,59369,525,3652735312931,527,19943934808603261])] block756 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block764 : Covered 764 := advance
  [(36,[4,6,14,58,4,6,6,4,4,14,2102,521,29429,4,4,26,6338,4,6,6,10,458,523,20611,523,3396445469,2571,1799171886729619,1291,2191391358036675943]),(5,[4,4,4,4,10,22,886,1545,48731,4,4,6,26,106,898,525,3712333,4,4,6,4,4,6,4,4,4,4,4,4,4,6,14,22,4373,29569,521,354829,521,4257949,781,6162297935619707417]),(23,[4,4,1202,4,4,6,314,4054,523,3818869,4,6,4,4,346,346,1082,523,64766357,1287,388598143,523,3567548985831681869]),(52,[4,4,6,1718,4,6,82,146,1545,17959,4,6,6,10,22,34,158,11626,785,7728790411,1549,1430764284784763893])] block760 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block768 : Covered 768 := advance
  [(1,[4,4,4,4,4,4,10,4,4,6,6,6,26,6598,527,4631797,4,4,4,4,4,4,6,10,10,46,394,478,529,324872701,779,5197963217,787,7704291339075503681]),(12,[4,4,146,166,4,4,6,4,4,4,4,4,4,4,4,6,10,26,5911,49921,4,6,62,1882,4406,779,385582279,523,230983835399509,1289,2799062117371250063,1285,5598124234742500127]),(13,[4,10,10,86,4,6,1754,13982,521,36786643,4,106,4,4,6,10,62,718,6669,667741,519,70780547,2829,5598124234742500151]),(13,[4,46,46,4,4,4,4,4,4,4,4,346,1138,789,25199873,4,4,4,4,4,4,4,4,6,6,4,6,4,15682,517,15683,519,94099,1303,216804097,523,5780314981475902499])] block764 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block772 : Covered 772 := advance
  [(16,[4,6,10,4,10,4,6,6,10,10,4198,781,944551,2823,9445511,4,22,1094,4,4,6,4,10,4,4,4,4,4,4,6,6,46,1811,13249,519,132491,521,1589893,521,19132772363,7947,5421564354456374791]),(98,[4,4,4,4,6,74,4,10,10,74,334,2827,308951,4,6,6,1226,4,4,4,4,22,706,781,62129,779,685531387,2577,376148998999985713]),(53,[4,14,4,4,10,14,14,82,566,527,11370941,4,6,26,4,4,4,4,6,6,6,6,4,4,4,4,4,4,4,4,6,6,94,1299,27073,519,108293,6675,140347729,777,10947122863,521,1742707234728937163]),(89,[4,4,4,6,10,4,4,14,38,62,523,16493,523,989581,4,34,4,4,6,34,4,6,1138,23266,777,39715063,523,8101872853,519,275463677003,1287,545187241904611487])] block768 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block776 : Covered 776 := advance
  [(102,[4,62,74,8458,4,4,6,6,6,22,7262,17378,529,37481113693,1803,363616502778856919]),(157,[4,4,4,4,4,4,4,4,4,10,142,142,521,50411,777,403289,4,6,12266,4,4,4,6,6,62,106,2575,118297,777,4353093007,783,56177744822400737]),(37,[4,10,4,4,4,6,302,4,4,4,6238,777,24953,4,10,446,794,8354,3339,3697939871,1295,334403489610252313,1543,3344034896102523131]),(1,[4,4,4,4,4,4,4,4,4,4,4,4,14,58,58,86,4,6,4702,519,14107,4,6,6,6,6,22,838,2575,746659,1573,10921427572733267969])] block772 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block780 : Covered 780 := advance
  [(91,[4,6,10,22,4,22,2066,1287,22727,4,4,4,4,22,2878,4,4,6,14,7558,1547,317437,783,80395364369,781,602957997184706791]),(93,[4,4,4,4,4,4,1894,4,4,4,4,4,4,10,14,14,146,787,572321,517,1144643,4,4,6,6,34,62,886,527,8404597,787,583064907411573569]),(18,[4,4,4,4,4,4,4,94,4,4,6,6,346,1838,5386,4,6,6,10,1678,779,75511,529,1163886659726437,787,7001942144914244993]),(67,[4,4,4,6,8158,12094,4,4,4,4,10,10,634,4,6,14,14,134,1803,19699,783,1248916601,517,2497833203,1295,1478660085769649737])] block776 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block784 : Covered 784 := advance
  [(13,[4,6,10,4,4,4,4,466,4,14,5158,519,36107,781,134606897,4,4,6,10,14,4,10,14,4,4,6,6,46,178,525,73693,1801,5158511,1549,2166574621,1547,8749076605552831111]),(107,[4,4,5462,4,4,4,6,146,10666,4,4,4,4,4,4,6,10,14,1214,7445,4079041,1295,38112176944057,521,416337420936878669]),(3,[4,4,4,4,4,6,6,10,34,1809,12241,4,4,15446,519,30893,4,6,74,214,4,4,6,6,6,6,26,26,26,1811,711829,523,16908786067,1289,12788494098908438543]),(16,[4,4,4,10,14,22,38,346,1906,4,4,10,14,4,4,6,38,4,4,4,106,134,779,28409,1291,6477253,1801,453407711,1285,906815423,789,8749076605552831241])] block780 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block788 : Covered 788 := advance
  [(73,[4,4,4,22,10834,4,4,4,4,4,4,4,34,4,4,4,10,14,14,214,13154,2575,689664221,517,1379328443,781,375177336497,777,3001418691977,781,1430764284790667993]),(14,[4,14,82,454,4,38,4,10,38,20914,4,4,4,4,4,6,26,1618,777,63103,779,1009649,3339,2006000922671,519,76228035061499,1291,9932360512443196703]),(85,[4,4,4,6,6,502,4,4,4,6,10,10,14,86,4666,4,4,4,14,4822,779,135017,2837,56888035776601,779,257020145638683319,519,1028080582554733277]),(83,[4,6,6,1618,4,4,4,6,10,14,62,3343,26041,4,6,14,4,4,10,2018,7066,523,71295941,521,2994429523,781,1135514750753346967])] block784 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block792 : Covered 792 := advance
  [(3,[4,10,4,6,10,22,2138,779,352771,4,6,4,6,6,10,10,14,14,783,22051,4,46,4,4,4,4,6,14,4282,1295,719377,1287,33091343,777,4378183226959,521,15444960751575533891]),(68,[4,10,2038,7862,4,6,8782,775,26347,4,4,14,4,6,6,6,6,10,166,783,67231,521,1882469,1805,1986718026417169271]),(43,[4,4,4,6,4,4,4,10,4,4,6,10,14,22,106,4367,244861,4,4,6,14,62,298,4,34,2978,519,50627,1295,19643073493,781,192392904742778921,775,1154357428456673527,519,4617429713826694109]),(32,[4,4,6,10,34,502,4,4,4,4,4,6,6,14,62,2579,62497,4,6,38,122,4,4,4,38,802,779,60953,779,423867163,529,6782078886540536221])] block788 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block796 : Covered 796 := advance
  [(13,[4,4,4,4,6,10,34,4,4,6,10,10,1322,525,198301,4,4,6,14,26,4,10,38,58,74,142,525,14474771,1293,15806449933,1811,12788494098908438641]),(33,[4,6,10,10,10,4,4,4,278,746,2582,4,4,4,4,4,4,14,4,4,6,6,46,94,1293,38917,785,17434817,783,9335922859885673,1549,7001942144914254751]),(87,[4,14,34,4,4,6,6,22,34,4,4,4,382,758,519,144779,4,4,262,5158,521,1351397,521,782615625053,1295,5268568387856797,2569,1253919276309917687]),(85,[4,4,4,4,178,214,7234,4,10,10,10,22,34,2829,46751,4,6,6,6,10,398,3085,53731,787,1384388885669581937])] block792 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block800 : Covered 800 := advance
  [(61,[4,4,26,586,6778,10558,4,46,4,6,6,6,6,3086,781,249967,519,11498483,527,3134257994576310629]),(24,[4,6,46,4,6,6,118,134,2498,1293,88871347,4,4,386,4,6,6,58,4282,779,1117603,521,862789517,1291,10581462784351177063]),(29,[4,10,4,4,4,4,4,4,4,4,6,6,6,26,58,142,4,14,22,2846,4,4,4,4,6,958,1293,22993,1291,5038732007,2847,932233464332022529,1543,9322334643320225291]),(43,[4,6,10,22,34,34,278,4,4,4,206,1318,779,543017,4,4,4,6,106,1346,1805,856057,787,6162297935619770671])] block796 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block804 : Covered 804 := advance
  [(4,[4,4,10,178,2078,17522,18922,4,10,10,5686,2825,142151,529,21790951389243426821]),(92,[4,4,4,4,4,4,6,1082,4,4,6,13094,4,22,218,4,4,4,4,4,6,46,62,1809,68449,1289,164140703,523,12895550190493,1811,1339486589386888897]),(61,[4,4,4,4,4,10,10,34,2122,4,10,158,206,521,81371,4,6,4,26,158,526,521,540203,519,3241219,791,3805680470430570401]),(3,[4,4,4,4,4,4,4,10,34,9818,4,4,4,6274,777,25097,4,4,4,4,6,14,14,15658,1291,2301727,519,9206909,517,18413819,787,3085301576285174321,777,24682412610281394569])] block800 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block808 : Covered 808 := advance
  [(18,[4,4,4,4,4,4,10,3902,4,4,10,22,1046,779,115061,4,4,4,4,6,6,4,4,26,4,4,6,6,1646,1803,29629,521,1540709,1295,221862097,789,15937437895497941441]),(33,[4,4,4,6,6,10,34,34,38,298,4414,4954,12734,6683,10251877366749912121]),(7,[4,10,34,4,10,2426,4,4,6,38,326,4,6,14,86,4,10,118,586,4873,172871,779,312205027,525,11602787623429,521,140741813872193771,2825,23926108358272941071]),(68,[4,4,6,34,626,4,4,6,10,10,2462,525,369301,4,4,4,4,4,4,4,4,4,6,14,4,6,10,14,134,1803,14071,1289,590983,787,151291649,3599,3567548985834768349])] block804 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block812 : Covered 812 := advance
  [(5,[4,74,334,4,4,4,4,4,6,10,818,1822,4,4,6,6,6,22,34,1214,529,12258973,3605,2192486918796961,2825,27094753342492844039]),(44,[4,14,34,1114,4,10,38,178,554,3238,16334,4879,61934520698111,523,8210411670865782827]),(43,[4,10,22,22,4,6,10,34,4,18838,1797,18839,523,9607891,4,4,4,6,4,6,4,818,12778,519,5226203,519,31357219,1291,752573257,2829,8749076605552894271]),(14,[4,6,14,202,4,14,26,586,1289,53327,4,4,4,4,122,134,781,65393,4,4,34,4,4,74,302,521,22349,521,1519733,783,22481038651215306247])] block808 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block816 : Covered 816 := advance
  [(8,[4,4,4,6,6,38,46,4,26,13402,4,4,4,4,4,4,6,3142,4,6,6,6,626,779,16903,2835,5098485697,521,888288769045523,2833,27949117829248335673]),(35,[4,10,14,26,26,158,3578,4,4,6,7382,521,44293,4,4,4,4,4,6,6,14,166,4883,167329,1811,12391631457494644811]),(14,[4,4,10,10,94,2326,4274,4274,4,6,446,1478,777,988783,531,24682412610281394701]),(67,[4,26,4,13142,15802,4,6,6,10,10,26,58,58,718,3859,1766226151,521,183395989947968243,2823,4768295738647174319])] block812 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block820 : Covered 820 := advance
  [(104,[4,4,74,118,4,10,4,4,6,6,14,3602,4,4,4,4,4,4,22,4,6,22,22,146,779,52999,783,18655649,517,37311299,527,16933807673749,519,169338076737491,523,1478660086071771413]),(72,[4,6,6,38,10202,4,10,10,14,22,74,4,6,6,22,4,6,10,14,838,1547,87991,523,17422219,1807,2481795096551,525,4329595781327274643]),(43,[4,4,6,10,7022,4,218,18022,3335,1964399,4,466,4,4,6,9742,521,58453,519,27239099,527,11272091938497300661]),(23,[4,6,10,14,934,4678,4,6,4,4,4,4,10,74,94,146,3118,785,7916414921,517,15832829843,519,94996979059,783,21790951389243428071])] block816 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block824 : Covered 824 := advance
  [(12,[4,10,82,218,4,4,4,4,4,14,62,4,4,566,914,4,4,6,22,2986,523,197077,523,101952661949,785,707959284573857,523,31638700427605669331]),(76,[4,10,10,4,4,6,6,10,14,94,527,59221,4,4414,9838,4,22,6122,1287,67343,3337,1462182597839,4875,4329595781331170951]),(43,[4,4,4,10,10,178,254,326,4,4,4,6,10,1174,4,46,21422,519,492707,1807,34706281081,787,12788494098908501801]),(99,[4,4,4,4,4,6,10,698,4,4,4,6,6,26,38,4,4,4,4,4,86,4,6,10,206,346,1803,534571,781,367784849,517,735569699,1297,13081371527017,5395,2191391358205887841])] block820 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block828 : Covered 828 := advance
  [(139,[4,6,202,4,4,6,6,6,6,10,22,4,4,10,6374,4,4,10,14,12514,779,875981,523,55835028941,1555,994980215728621,777,602958010731544327]),(67,[4,26,38,922,4,4,4,4,4,4,4,4,10,14,58,791,259841,4,4,4,158,4,4,4,4,4,22,998,783,175649,779,111010169,2573,6568985709449459687]),(3,[4,4,4,4,4,4,6,6,6,10,2342,4,34,74,122,878,4,6,10,34,34,34,1549,147391,525,4965305354963,4377,50236179010516854721]),(17,[4,4,4,6,14,178,6866,4,4,4,4,6,10,10,802,4,4,4,4,4,4,4,4,10646,787,1362689,5907,655725946801,1297,33658554486099839017])] block824 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block832 : Covered 832 := advance
  [(41,[4,4,10,10,10118,4,6,14,4,4,10,62,1226,4,38,4,10,46,466,3337,53591,519,2036459,781,773976607541,521,32507017516723,525,16445300161710165701]),(51,[4,10,4,6,14,58,4,34,34,4,4,4,10294,777,41177,521,23800307,4,6,6,10,4,22,4,4,6,14,514,523,21589,1799,474959,779,42746311,525,1239163145749486987,1799,12391631457494869871]),(6,[4,4,4,4,6,626,694,4,6,202,4,4,6,26,4,94,4,4,6,4,4,4,38,1226,521,46589,517,93179,521,1118149,1287,105106007,523,16396537093,1545,9936301478359,1809,51801198713570368753]),(82,[4,6,6,6,74,4,4,4,4,4,10,4,4,4,26,1382,521,35933,517,71867,4,2326,4,6,6,10238,1289,92143,519,214324619,785,2464458782987681,781,4923988648409386639])] block828 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block836 : Covered 836 := advance
  [(185,[4,4,4,82,134,394,1018,8902,4,4,4,4222,777,16889,787,165651046884937673]),(53,[4,74,4,4,4,4,4,4,46,4,4,4,6,6,4,14,46,758,1801,122039,3341,8786809,4,38,4,14,4,4,22,38,62,1801,12959,2821,25919,519,362867,519,13788947,787,178348761779381057,519,13197808371674198219]),(114,[4,4,10,10,4,4,4,6,22,4,10,14,1382,521,48371,1545,3192487,519,12769949,4,4,4,1754,4,14,4,4,4,4,4,958,781,15329,1287,214607,779,1505682713,525,1922749145519163701]),(92,[4,62,4,4,46,4,106,142,1522,1289,5727287,4,6,4,4,4,6,4,4,4,4,4,4,194,278,785,862913,775,5177479,519,20709917,775,124259503,523,65473624926569213,1287,4059364745447291207])] block832 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block840 : Covered 840 := advance
  [(1,[4,4,6,6,10,4,6,422,1894,777,1198903,4,626,4,4,4,4,10,1618,16586,1551,536722961,519,335988573587,527,72507187591051510981]),(12,[4,4,6,542,4,6,6,14,14,14,14,22,22,94,818,4,4,4,4,4,4,6,46,74,1299,163393,793,16424972389906543,1291,53414010211976077837]),(69,[4,10,134,4,6,542,4,4,10,6514,521,65141,521,105919267,4,6,22,58,4,4,4,46,746,779,68633,523,131363563,2827,9322334643323775071]),(69,[4,4,6,6,302,482,4,6,10,14,22,1966,4,4,166,19486,521,3234677,527,7345078104211,527,9622610542452330037])] block836 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block844 : Covered 844 := advance
  [(5,[4,6,26,4,4,6,6,6,6,6,14,86,1555,292573,4,6,34,46,4,38,4,38,4,4,10,10,166,226,525,937901,3335,35640239,519,1354329083,779,3177256028719,779,72507187591051510987]),(123,[4,6,14,34,58,74,206,4,6,6,10,1306,2827,58771,4,4,10,10,22,706,781,388301,1811,1800805248776958187]),(39,[4,4,4,4,6,6,2018,4,4,10,26,46,4,34,1574,3335,26759,4,4,4,4,10,14,4162,783,1165361,527,186479692094021,1809,27094753342492875217]),(3,[4,6,106,4,38,106,194,694,4,34,34,34,4,4,6,6,22142,1291,398557,523,3916221083,3341,265477596061451759,521,84421875547541659363])] block840 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block848 : Covered 848 := advance
  [(49,[4,4,4,2942,4,4,4,14,38,934,781,496889,4,4,6,10,26,4,4,4,4,10,214,1082,783,4630961,2829,3612149581,781,21121646442630493913]),(88,[4,4,22,326,394,802,2798,3602,8914,531,6362458184439265613]),(41,[4,6,6,6,6,6,6,6,4,4,34,34,1082,523,625397,4,4,4,6,26,794,4,6,6,58,326,779,85087,1807,10539216169,789,28829883319018462783]),(121,[4,4,4,6,6,6,14,4,6,14,2638,1545,55399,4,4,38,166,4,4,4,6,6,4,142,866,1287,61487,777,1106767,519,4427069,779,27925951253,1295,584792374369749967,519,2339169497478999869])] block844 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block852 : Covered 852 := advance
  [(3,[4,10,38,3778,4,19498,4,4,4,10,22,538,1549,118361,4,254,934,519,118619,1289,273749257723583,523,98251346089571174531]),(13,[4,6,14,38,4,6,5242,775,15727,4,4,6,6,2026,523,36469,4,6,2138,4,58,878,1287,25463,521,163319683,783,74749993858959671743]),(138,[4,4,4,4,34,274,2566,781,23904857,4,6,22,142,394,4,14,4786,1287,33503,525,30928026427,4359,1478660098059311879]),(77,[4,10,46,4,4,4,10,358,4,6,6,10,302,779,13591,4,4,118,458,18058,523,487963277,783,47484467707582121,1801,10921427572743887831])] block848 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block856 : Covered 856 := advance
  [(169,[4,4,4,4,4,10,2038,2462,4,262,3734,11486,1289,2809211423,787,563815025229687521]),(17,[4,14,46,2042,4,178,794,519,70667,4,22,34,178,4,4,6,6,6,10,358,1807,96661,1291,3217458047,525,74749993858959671939]),(77,[4,6,2942,4,6,6,6,4,62,146,1714,1289,3878783,4,10,10,14,14,22,482,3343,6494951,1293,1360395298330183,777,12006848903062195159]),(38,[4,6,6,14,146,178,6098,9206,4,4,14,62,118,142,781,3636053,787,41774572681288338403])] block852 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block860 : Covered 860 := advance
  [(127,[4,6,34,398,4,6,14,34,4,4,6,4,4,4,4,4,4,4,6,14,14,4,4,386,2042,521,788213,4375,14831015809,1545,177972189709,523,127072143452227,1547,2579310367793303647]),(71,[4,4,6,10,82,1138,4,22,122,146,1289,97967,4,4,6,6,6,4,4,4,6,4,6,6,94,106,1547,44839,1291,1076137,525,116222797,2577,15937437895502638261]),(43,[4,4,4,4,4,14,278,1346,4,10,4286,4,4,6,6,6,10,4,4,4,6,34,794,1293,161977,527,87467581,3337,1874430260831,787,39277801384630492769]),(12,[4,4,4,4,14,886,4,4,4,4,4,14,13306,783,1490273,4,4,334,2582,3274,523,1411729157,783,52192604675316471689,517,104385209350632943379])] block856 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block864 : Covered 864 := advance
  [(20,[4,6,6,82,11626,4,4,58,1018,4,4,6,6,2638,14038,1293,333290197,523,19678786391669,781,84421875547541659987]),(32,[4,4,6,4,4,14,3578,521,50093,4,4,4,4,6,26,4,4,4,4,4,6,14,106,2833,35617,4,74,158,1546,1801,4518959,1809,100433899926673,523,60372424188321967069]),(52,[4,4,6,6,4,4,46,4,10,38,254,878,2606,4,4,4,4,6,6,10226,1295,736273,2831,10162607030827331,521,934959846836114453,1547,33658554486100120309]),(209,[4,6,10,10,134,4,4,38,122,254,523,588773,4,74,482,3994,521,35614499,783,210736996968256351])] block860 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block868 : Covered 868 := advance
  [(91,[4,4,4,4,10,26,5938,523,771941,4,4,6,6,10,4,4,4,4,4,4,6,6,6,10,46,3601,24841,4,4,4,10,10,958,781,95801,779,19038341129,525,3426901403221,519,5290731392207643923,1285,10581462784415287847]),(56,[4,4,4,6,118,4,6,10,10,38,4,74,586,519,21683,1549,61796551,4,4,4,4,6,6,22,4,14,134,502,1801,235439,1297,372935377,1295,32633305982990373433]),(41,[4,422,4,4,6,14,26,134,6934,2575,253659589,4,4,74,74,586,622,525,498989549,1289,53414010211976122343]),(17,[4,4,4,38,4,6,6,10,13646,3851,614071,4,4,4,4,14,82,86,886,4,6,4666,775,13999,787,1224534638993,781,114296583965762716457])] block864 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block872 : Covered 872 := advance
  [(24,[4,10,38,4,4,6,10,34,74,4,4,6,6,9946,523,179029,4,4,6,262,298,634,525,74250277,529,501676040220585421,3337,95318447641911229991]),(76,[4,15182,4,4,6,6,10,14,34,1006,2577,10774261,4,4,4,34,134,4,4,4,4,4,4,4,4,4,4,26,791,13313,523,60654029,517,121308059,521,19842945189451615619]),(185,[4,4,4,4,4,4,4,12722,4,4,4,4,34,1762,781,239633,4,4,4,4,4,6,4,6,10,58,74,1547,32191,1295,3090337,789,602959068944368769]),(32,[4,4,10,4,6,4126,519,12379,3335,123791,4,4,4,4,4,4,4,4678,785,299393,4,4,8782,4,14,8986,1287,62903,521,1104828293,1801,81894643423006221719])] block868 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block876 : Covered 876 := advance
  [(18,[4,6,6,10,10,14,12202,4,86,5722,4,6,22,58,4,4,4,26,274,779,14249,779,27272587,521,6710310941003,529,128959762210836804451]),(144,[4,4,6,12538,13042,4,6,26,4,4,6,6,4,4,10,502,746,779,1872461,523,67408597,1289,5257870567,1293,2579310386420093797]),(4,[4,4,6,4,4,4,10,14,86,781,12041,4,4,4,4,4,4,10,38,878,785,1334561,517,2669123,4,4,4,4,6,10,94,4,6,10,3194,777,47911,3601,540436081,525,208428319095005537797]),(14,[4,22,46,4,6,134,6982,777,1403383,4,4,4,4,26,226,4,6,4,10,4,6,6,17662,777,158959,2823,1589591,519,9537547,1289,28021313087,777,224170504697,1291,159186120148954115207])] block872 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block880 : Covered 880 := advance
  [(36,[4,4,4,8506,4,6,38,158,4,4,4,58,74,94,766,3566,785,275510201273,779,2481244872664639,779,84421875547541677337]),(7,[4,34,4,6,82,886,4,6,6,10,4,4,62,178,218,4,478,2174,519,519587,525,625023672389,779,56252130515011,1547,6130244679264868759,1287,208428319095005537807]),(29,[4,4,6,6,62,4714,4,6,4,4,4,4,6,838,1418,4,4,6,22,7466,523,492757,1297,7026423107857,1287,42158538647143,1807,110894325959908712917]),(13,[4,6502,4,6,46,12326,4,6,46,362,521,24979,4,4,4,6,14,26,1226,2575,1338793,781,28441973999861419,519,184929714947098946339])] block876 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block884 : Covered 884 := advance
  [(16,[4,326,4,4,11678,519,23357,4,4,6,10,4,4,6,58,1714,5899,298237,4,662,3862,519,1278323,525,22874592993061,1289,174175889143689803303]),(41,[4,6,6,8006,4,4,4,1454,4,4,34,58,4,6,4,4,4,4,22,4,6,46,1402,521,96739,779,8513033,517,17026067,519,102156403,523,201452426717,779,1171647313786073,779,84421875547541703943]),(4,[4,34,4,4,4,6,2234,3134,1805,42008137,4,4,4,6,58,4,4,4,22,194,4,4,4,6,6,866,1805,31177,781,266126873,3341,185224303609,521,264551549339039858723]),(14,[4,6,6,10,4,6,10,158,4,6,6,6,622,4,6,14,22,4,4,14,4,6,10,4,4,14,10394,521,145517,777,4365511,521,122234309,2827,56472250759,781,948394979246647,779,2247696100814553391,779,202292649073309805191])] block880 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block888 : Covered 888 := advance
  [(17,[4,4,4,4,4,4,4,14,386,4282,5458,4,6,4,4,6,1774,5906,1291,31431733,1543,188590399,787,23818538732249242577,777,190548309857993940617]),(4,[4,6,6,6,6,134,446,4,4,6,10,14,4,6,6,74,82,4,4,4,10,82,12706,781,10418921,525,284499056827,2573,119489603867341,529,289217655763874584723]),(12,[4,10,514,4,4,19814,4,4,4,6,4,6,14,14,142,4,4,4,4,4,14,4,4,22,934,521,20549,783,4602977,525,96082541899,2827,2305981005577,521,91381415289005357,1545,234850237292743767491]),(1,[4,4,4,4,4,4,10,23846,4,4,6,10,538,1547,16141,4,4,6,38,202,523,23029,4,4,14,16894,519,118259,4869,236519,791,335433994275434973761])] block884 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block892 : Covered 892 := advance
  [(36,[4,4,4,2062,2978,4,4,4,6,10,14,4,4,6,206,698,4,6,9094,1287,27283,525,11768904013,3343,9885879370921,781,121411173513469691513]),(29,[4,4,4,10,4,4,6,766,4,6,14,4,6,4,4,62,1238,521,76757,1287,460543,4,4,4,4,10,4,4,4,206,1318,779,543017,1549,43441361,779,840277818198967,523,3861916852442452333,779,154476674097698093321]),(35,[4,26,26,4,4,4,26,302,4,14,74,106,4,4,4,4,4,6,22,146,23662,1811,912028129,1291,25038820253567,781,393209633262016169,521,132904856042561465123]),(39,[4,4,4,4,6,10,118,6514,4,4,6,10,4,4,10,14,14318,4,4,4,4,4,4,4,4,6,6,38,1303,43777,523,21937968011,1285,43875936023,5387,2632556161381,2835,121411173513469704721])] block888 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block896 : Covered 896 := advance
  [(4,[4,4,6,10,14,62,4,4,6,3338,521,20029,4,6,6,4,4,6,14,14,82,525,24109,521,433963,4,4,4,10,58,5422,781,3144761,3603,355885749777096359941]),(61,[4,4,22,3446,519,37907,4,4,46,386,466,523,4137149,4,4,4,4,10,14,4,4,82,4594,521,376709,783,210957041,1289,66167480560138087727]),(13,[4,6,34,566,4,4,4,26,2306,4,4,4,10,22,542,779,59621,517,119243,4,4,6,4,4,4,6,6,1622,1293,58393,521,700717,783,10019318775163673,779,289217655763874584819]),(54,[4,6,6,6,122,866,4,4,4,10,10,10,26,38,1805,61751,1285,123503,1285,247007,4,4,4,4,6,6,4,4,4,4,4,4,14,14,1094,787,1715393,1295,247016593,1297,87025570617208645603])] block892 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block900 : Covered 900 := advance
  [(48,[4,4,4,19562,4,6,4,4,4,4,4,4,4,4,4,4,6,26,1305,39937,1287,239623,4,1142,1618,12422,521,5738206259,781,107591485012431134537]),(5,[4,4,4,6,4754,4,10,26,314,1545,20411,4,4,6,346,454,523,471253,4,6,6,6,14,3862,781,729919,1809,400528572423567315097]),(204,[4,7694,4,4,4,4,10,10,10,26,783,13001,517,26003,4,6,4,6,1306,4,4,4,6,14,2062,5901,173209,777,678632863,775,4071797179,1801,814632580098361679]),(6,[4,6,6,14,62,4,4,6,6,14,4,6,6,10,14,142,514,1478,4,4,6,8222,521,49333,1555,419096453888071,3853,105612306379793893,525,412521668719474946059])] block896 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block904 : Covered 904 := advance
  [(18,[4,6,22,758,4,6,14,2258,4,4,6,662,6542,4,4,6,6,6,358,525,19333,1549,251182301197,1291,11910562358159347,779,297930806826997905859]),(23,[4,4,6,6,706,6238,4,4,4,3118,777,12473,4,26,106,514,3022,1291,535114607,529,264551549339039859973]),(172,[4,4,4,10,38,4,6,6,58,4,4,6,6,6,1262,4,4,6,10,10,38,4,10,14,26,38,1547,17291,527,98558701,527,6716578355749,523,3506053901700979,1549,2664600965292744041]),(162,[4,4,18362,4,4,4,4,4,4,4,6,4486,4367,215329,519,861317,4,38,4,4,10,46,13766,2571,3166181,2823,120314879,523,3805680600343353533])] block900 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block908 : Covered 908 := advance
  [(17,[4,2138,2594,4,6,10,4,26,74,766,1289,368447,521,11053411,4,10,10,14,14,86,214,527,11272451,523,345511376563766727947]),(49,[4,4,6,5426,4,6,6,10,4,4,4,4,10,7342,781,293681,3595,26431291,4,4,2858,4,6,6,14,26,34,1549,27847,521,159173453,525,136968296262749445589]),(140,[4,6,6,46,4,4,6,6,4,4,4,10,14,326,2829,45641,523,1643077,4,4,4,4,6,10,4,6,22,278,11318,523,51915667,2831,12459760081,781,8475550918848224119]),(29,[4,86,16022,4,4,4,4,4,34,4,6,6,22,4,10,22,358,662,1094,525,3565012331,523,705872441539,783,383994608197217,521,264551549339039863283])] block904 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block912 : Covered 912 := advance
  [(37,[4,6,6,6,6,6,6,6,14,4,4,4,4,4,4,4,4,6,6,6,6,10,2843,103681,4,6,14,146,314,4,4,6,14,14,478,525,140533,525,67647245947,791,214746510889072310527]),(29,[4,4,4,4,4,6,14,8578,4,6,6,10,26,134,4,4,4,6,6,6,4,4,4,58,274,362,523,2876453,517,5752907,1295,1242627913,783,97409602100071,3347,280754734449641436769]),(81,[4,38,4,6,14,12542,1289,263383,4,22,4,4,4,6,6,26,26,4,6,10,34,34,46,226,1807,22533331,1809,274185571609,2823,6032082575399,1289,60372424188339963047]),(1,[4,4,46,4,14,74,142,521,36779,4,142,4,6,10,1006,521,15091,519,2142923,4,4,1934,4,4,6,6,1346,523,24229,521,93717773,525,679541947228839136973])] block908 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block916 : Covered 916 := advance
  [(56,[4,6,6,26,4,6,6,4,6,10,4,4,6,118,134,974,525,23101333,4,6,6,62,4,4,4,46,914,779,84089,4363,46921663,779,32518588856303371,1545,585334599413460679,779,136968296262749798887]),(6,[4,4,4,6,82,4,4,4,4,4,4,6,26,662,1291,51637,779,826193,1291,406486957,4,4,4,146,1094,4,4,1202,1994,521,2396789,781,765649452473,519,622453032128931789323]),(12,[4,6,38,5318,4,4,6,10,22658,4,14,34,4,4,6,6,6,6,10,134,202,2579,10962541,1801,2609084759,2573,1773499274082661,779,537593740955580698287]),(49,[4,194,206,262,4,4,4,38,766,779,58217,4,4,14,38,94,4,4,22,2206,521,48533,525,1213519133,525,184929714947099119763])] block912 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block920 : Covered 920 := advance
  [(71,[4,4,4,4,34,14614,521,496877,4,4,4,4,866,4,4,4,6,10,10,4,6,14,26,46,1894,525,11892427,1807,7135456201,781,49434440560529,521,98251346089575871733]),(48,[4,4,4,6,46,4,26,4,10,10,10,94,1138,3341,6685751,1287,173829527,4,6,14,22,4,22,62,13382,1289,4563263,779,2108227507,2831,202292649073309952329]),(38,[4,6,526,4,34,778,5806,1801,38395079,4,6,34,106,542,6326,781,4633877239,523,280754734449641458219]),(81,[4,14,22,178,4,94,818,1287,38447,4,4,4,6,14,4,10,22,4,38,274,3134,521,8157803,521,897358331,4877,150756199609,1805,79441670148869158439])] block916 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block924 : Covered 924 := advance
  [(37,[4,254,698,4,14,22,58,106,4,4,6,14,698,4,6,10,4,10,3326,4871,16631,521,498931,1293,14626661197,1293,3462101452007507,521,306901445314657465523]),(35,[4,6,58,194,4,10,4,6,6,4,14,58,122,1289,24767,777,445807,3335,4458071,4,4,4,4,4,4,6,14,14,14,278,974,2841,4457990209,781,335433994275434988643]),(35,[4,4,14,46,334,386,4,6,6,6,6,4,10,10,10,10,58,4,4,4,6,10,26,46,158,7441,2834521,527,102751386251,781,16645724572663,527,345511376563766742533]),(56,[4,6,1382,4,6,218,358,586,4,4,6,2042,4,6,22,3314,777,109363,523,1339915477,4365,45959553752531227,777,190548309857994467143])] block920 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block928 : Covered 928 := advance
  [(18,[4,4,4,4,4,10,22,74,118,1238,5534,7762,4,4,122,194,521,23669,1563,604490895403729929761]),(69,[4,4,4,6,4,4,4,4,6,6,4,4,58,2122,521,123077,523,4430773,519,17723093,4,6,26,794,4,6,14,4,6,6,6,10,14,262,1551,247591,777,10398823,523,322009953019,1805,136968296262752826409]),(53,[4,6,4,6,3578,4474,2825,24011959,4,4,4,4,4,22,58,17926,4,4,6,22,262,1803,17293,787,1582210999073,521,227951913834539484043]),(33,[4,4,4,6,6,6,14,34,4,4,4,4,4,4,6,6,6,22,4,4,6,6,6,6,6,1546,1297,751357,4,218,10618,519,1157363,1817,16529219782561729,1299,424867065290966682217])] block924 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block932 : Covered 932 := advance
  [(18,[4,4,34,4,86,526,4,4,6,6,194,346,4,4,4,4,4,4,4,4,14,26,789,23297,4,4,4,4,4,6,6,218,1297,31393,529,441827921559637,521,9993263929835869667,521,679541947228839137357]),(38,[4,4,82,12706,4,10,10,14,26,34,3597,77351,4,6,46,58,482,10006,1549,4825303447,523,194438951379421176563,1285,388877902758842353127]),(14,[4,14,4,118,4058,1287,239423,4,4,4,6,46,2818,1805,777769,4,6,6,10,614,22478,781,310533571,1803,809567547639319166279]),(37,[4,10,14,302,4,6,10,22,326,1547,53791,4,4,6,6,46,86,398,4,4,4,4,6,26,26,26,779,13183,519,52733,517,105467,1553,747254366533,1805,424867065290966693711])] block928 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block936 : Covered 936 := advance
  [(6,[4,4,4,14,982,20318,4,4,10,38,554,3337,52631,1285,105263,4,4,6,6,6,6,26,17482,529,36817093,527,541272199393185782789,517,1082544398786371565579]),(38,[4,6,1046,4,4,10,14,466,779,32621,4,46,3494,519,80363,4,4,4,4,4,6,94,23578,1809,53191969,781,437574915099732821407]),(5,[4,6,6,6,10,10,2558,4,4,4,4,7466,779,59729,4,4,14,14,4,26,362,4,4,58,214,521,12413,521,58415579,1289,5724726743,1285,11449453487,2835,1180794478907750962951]),(119,[4,62,4,4,4,4,4,6,6,862,2573,31033,519,124133,4,4,4,6,58,982,2302,4,4,6,10,446,2571,13381,1297,5263257597817,1289,40507325234168694983])] block932 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block940 : Covered 940 := advance
  [(20,[4,10,1094,4,4,22094,519,44189,4,22,26,122,4,6,6,6,6,142,4,10,3338,1543,16691,527,191979883,1803,3349281038819,523,809567547639319166771]),(49,[4,4,6,10,4,6,4,4,4,6,6,6,26,2174,1297,3052297,1287,18313783,4,4,734,3734,4,6,6,10,26,202,1805,118171,523,323877877277,1805,355885749777096533461]),(76,[4,6,10,4,14,1126,4,6,1202,4,4,10,10,10,118,525,29501,4,22,26,302,302,1291,6521087,523,693717186838723,1801,5467878866662814687,521,164036365999884440611]),(13,[4,4,26,166,4,26,18442,4,6,22,194,3238,4,4,4,22,62,74,781,100937,781,1046195653207,1289,250821223073765423,523,1082544398786371565669])] block936 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block944 : Covered 944 := advance
  [(32,[4,6,206,4,4,4,4,6,6,10,262,1809,94321,4,4,4,158,1198,779,378569,4,4,6,10,82,23614,1549,29045221,781,640938861809840797123]),(16,[4,6,10,14,14,14,22,4,4,6338,4,4,6,10,9242,4,4,4,122,10834,779,2643497,525,732935978221,521,9290696459929397,1553,1051613932299408446431]),(5,[4,38,16582,4,6,6,10,26,158,4,6,4,6,298,514,4,4,4,4,4,4,6,386,1297,37057,779,8514142207,519,51084853243,527,4721772985250491,2825,1487632353187049193479]),(76,[4,6,6,10,278,17074,4,22,1294,4,4,10,14,34,4,34,3098,519,52667,523,62673731,1285,125347463,1289,1784195788343,783,190548309858003229411])] block940 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block948 : Covered 948 := advance
  [(60,[4,218,2762,4,4,4,4,4,4,10,10,26,86,4,6,4,4,4,6,6,6,4,4,6,22,13726,1803,905917,1807,195678073,2823,1174068439,791,1050086811841601,521,316137035399408713859]),(51,[4,4,4,4,6,26,1882,4,6,74,118,777,13099,4,4,4,10,10,14218,4,6,10,10,14,74,781,38851,783,55238351801,1299,424867065290966912017]),(150,[4,4,4,4,6,6,6,14,34,4,10,278,4,6,46,62,218,779,466303,4,4,4,6,6,62,586,1295,653977,523,423882497473091,2837,21790951430096662129]),(67,[4,4,6,62,5938,4,6,382,2194,521,1257163,4,4,4,4,10,74,4,6,6,6,10,22,46,1551,68311,781,101100281,517,202200563,1295,280754734449644111893])] block944 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block952 : Covered 952 := advance
  [(54,[4,4,14,118,4,6,10,94,4,4,6,10,38,38,525,21661,523,30542011,4,4,4,4,4,4,1286,4,22,142,262,1289,204623,783,4210322849,517,8420645699,525,424867065290967058229]),(39,[4,4,6,4,4,14,5594,521,78317,4,4,4,6,10,10,22,22,166,1811,6025801,4,4,4,14,4,4,46,4,10,34,274,1545,23291,521,2142773,779,119995289,525,679541947228839168157]),(83,[4,4,6,6,118,122,122,4666,4,4,26,58,4,6,6,634,2402,523,6852907,2825,5167091879,1797,10334183759,531,190548309858017278789]),(73,[4,6,1262,4478,4,4,4,4,4,22,46,358,4,4,6,1286,5582,523,21535357,787,31208694798689,1291,264551549339046044407])] block948 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block956 : Covered 956 := advance
  [(23,[4,6,1042,21214,4,4,10,46,466,3337,53591,1285,107183,4,4,4,4,4,4,4,4,6,22,134,1174,1295,10382857,519,41531429,777,332251433,781,1180794478907750964199]),(3,[4,6,3254,4934,4,34,4,4,6,26,86,214,3338,4406,529,2639050285093,519,89727709693163,523,2160899332294829327203]),(67,[4,6,4,6,22,13738,4,6,34,2734,4,4,10,34,94,218,1046,525,455485931,1285,910971863,779,127020450745543,779,57585229427294901223,519,345511376563769407339]),(1,[4,6,10,10,46,8014,4,6,26,278,566,706,4,34,9518,1287,161807,783,175253963939107,5391,2422737085588806034051])] block952 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block960 : Covered 960 := advance
  [(37,[4,4,34,86,17998,4,4,6,6,6,6,10,4,6,34,382,521,19483,4,6,6,6,4,6,14,14,134,1803,19699,523,1063747,2579,33574472137621,525,883447637017103832197]),(12,[4,4,6,34,58,4,4,10,26,20386,4,4,6,6,4,4,4,34,622,777,21149,517,42299,4,6,6,8714,777,78427,525,119425812229,781,316499899053051221,1293,1872413402797851023437]),(1,[4,46,4,6,6,3242,4678,779,68247343,4,4,6,6,4,6,6,6,6,34,1538,22054,1297,23353267303,1547,840717622909,1289,2639330222933498316203]),(7,[4,2426,4,62,4,10,10,206,958,523,2466851,519,152944763,4,4,4,6,6,914,4,4,4,6,6,38,274,1295,187417,5903,6166768969,1289,2288142594734128375823])] block956 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block964 : Covered 964 := advance
  [(54,[4,10,22,1214,11846,18322,4,6,4,4,4,4,6,22,4,34,3098,519,52667,1807,27808177,775,166849063,527,604490895403730315531]),(33,[4,6,4,4,4,6,326,5114,1289,2500747,4,6,6,14,22,38,62,3238,4,4,6,10,482,523,14461,1299,19112772919087,521,191184838156352231957,775,1147109028938113391743]),(3,[4,4,4,4,4,4,4,6,6,394,6442,4,18806,4,4,10,106,674,1138,1547,101629091,1285,203258183,519,3822473389499,1305,2794176918319711061377]),(92,[4,4,4,346,4,46,4,6,6,6,38,74,525,37963,519,1746299,4,10,14,46,382,566,2042,527,88852861931,781,214746510889144822697])] block960 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block968 : Covered 968 := advance
  [(16,[4,4,10,14,82,4,4,4,4,6,6,34,5638,2577,6900913,4,4,4,4,4,6,6,6,6,62,4,4,4,4,4,10,8014,521,80141,777,641129,3351,51515997409,527,2040612569147195553581]),(18,[4,4,4,4,4,4,6,6,26,58,706,4,6,194,13406,521,3901147,4,6,4,4,4,6,4,4,4,4,4,2878,781,46049,1803,1105177,1543,6631063,1307,1982960249624975889217]),(41,[4,6,14,22,4,4,6,14,46,86,3597,83077,4,4,6,46,86,94,1942,4,6,16862,3591,50587,529,27398926690693,2829,1051613932299408490783]),(7,[4,58,4918,8654,4,14,14,14,22,1546,4,38,4,4,4,74,142,779,21017,1287,798647,1807,4658554272527,4875,2874912140903608250639])] block964 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block972 : Covered 972 := advance
  [(1,[4,4,4,62,4,26,134,7642,1289,6656183,4,4,4,6,6,4,4,4,4,4,14,86,514,23846,787,29514480353,1293,2125042585417,781,3507878738169513461129]),(87,[4,22,38,4,4,6,4,4,4,4,4,4,4,14,14,14,118,4,6,6,6,38,4618,19358,1295,22929880087,1305,59396093865039233,1545,712753126380470797,521,297930806827036793147]),(35,[4,6,34,118,358,4,4,6,10,14,22,22,527,50821,4,4,4,6,6,6,6,202,674,2326,785,6412775023,519,25651100093,783,1404282281210819631367]),(32,[4,4,6,6,10,10,194,4,6,6,6,4,4,46,4,4,4,4,4,6,6,14,1454,4879,366409,519,1465637,4,4,6,6,4,6,46,998,777,68863,1547,2479069,523,334274203179677,779,18050806971702559,529,1575835448629633400701])] block968 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block976 : Covered 976 := advance
  [(14,[4,4,4,1622,2258,4,4,6,3566,521,21397,4,26,314,4,4,974,4358,521,4244693,521,17326836827,783,2715669753945387483689]),(1,[4,86,4,4,14,14,62,4,26,46,542,521,162059,523,492335243,1285,984670487,4,4,6,10,10,10,10,3646,6982,531,47730697501,521,4041914787171704356883]),(127,[4,4,14,26,4,4,4,4,6,6,14,4,10,22,94,1114,2174,4,58,3134,1287,90887,527,284496580527611,2833,286772553171831889,523,104385209354546807597]),(87,[4,4,4,6,4,4,6,22,94,13966,1549,43322533,4,4,4,4,4,4,6,206,2458,4,6,4694,775,14083,525,21392696653,779,342283146449,4365,355885749777135247609])] block972 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block980 : Covered 980 := advance
  [(49,[4,34,4,4,4,6,6,6,142,4,14,26,26,46,523,54419,4,6,4,22642,517,22643,519,135859,4,38,15214,1799,289067,2581,32775519621898842553,519,1114367667144560646803]),(28,[4,10,10,14,14,4178,4,26,1966,6998,4,4,6,6,10,142,718,527,4588021,523,410294981872283,1807,2099910231971438008151]),(3,[4,4,4,6,26,74,4,14,4,62,134,3958,1289,8220767,519,115090739,4,14,22,22,58,4,6,6,10,14,214,525,67411,1293,3311632787,1297,4399860128302393541593]),(30,[4,4,6,22,22,62,4,4,4,4,446,4,22,106,218,4,166,1214,2042,521,102878003,523,13075176913283,519,5831528903324219,777,46652231226593753,1295,2099910231971438010037])] block976 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block984 : Covered 984 := advance
  [(18,[4,4,34,4,10,10,8266,521,206651,4,4,4,6,6,10,2126,4,4,4,6,38,4,4,4,10,38,46,142,783,1241081,2573,565932937,1809,216571216331161,523,3043316772971451123149]),(73,[4,22,134,4,6,14,46,4282,4,4,26,758,521,19709,4,4,4,6,6,22,4,4,14,26,74,523,13469,779,2666863,519,10667453,1295,434829621309258463,1289,640938861809846974463]),(23,[4,4,14,4,4,12898,517,12899,1797,25799,4,4,4,6,10,10,226,2831,67801,4,4,4,4,794,1466,4,4,6,2042,521,12253,783,57050164049,525,2794176918319711062629]),(37,[4,4,6,14,4,4,4,4,4,4,6,6,6,22,5909,19009,4,4,10,22,1858,4,4,4,4,10,10306,4,6,14,22,62,1291,14323,783,5904513521,525,1206764473421981,2829,1926908413523388693637])] block980 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block988 : Covered 988 := advance
  [(72,[4,10,14,46,4,6,14,34,38,8422,525,57126427,4,4,4,4,4,566,4,502,3446,519,864947,783,7832960033,1805,720425121425738266511]),(16,[4,6,6,10,10,14,38,17074,21458,22994,4,4,4,74,398,521,29453,517,58907,1815,3712616739400920349951]),(24,[4,6,34,4,6,14,26,4106,523,1120939,4,4,4,6,10,46,142,2434,4,10,22322,519,111611,2835,26617361828521,1803,3043316772971451124339]),(92,[4,6,6,22,34,46,12542,4,4,6,6,6,10,14,158,274,4,10,4406,1799,22031,1557,901308919141,785,437574915099805329199])] block984 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block992 : Covered 992 := advance
  [(23,[4,4,4,14,74,74,134,4,4,6,6,6,4,4,4,4,4,5182,781,82913,4,6,758,4,6,10562,775,31687,4361,72056239,527,645235085974357,783,1657121138143126519109,517,3314242276286253038219]),(60,[4,10,14,10814,4,4,6,6,22,62,2906,4,4,6,10,58,4,6,22,3046,1545,100519,525,174903061,529,3119750796342709,523,1180794478907751929411]),(17,[4,4,6,6,10,14,22,38,2722,5702,4,142,998,4,6,34,1126,521,57427,1289,4069162367,535,4157930186724966539581]),(32,[4,6,4,4,4,6,3506,10886,1293,228997897,4,10,4,6,4,4,4,4,4,4,10,202,1553,32321,4,4,10,4,4,4,4,58,226,781,52433,777,1048661,777,203362633087,1799,2033626330871,777,2794176918319711069723])] block988 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block996 : Covered 996 := advance
  [(83,[4,166,422,4,4,4,4,6,10,4,58,4,6,278,5314,4,4,26,34,1382,1289,305423,1285,610847,779,1353599079487,1287,78508746610247,2831,18842099186459281,521,659963366104922776307]),(3,[4,202,302,4,4,4,46,4,4,4,6,26,15866,1293,2475097,779,455417849,4,14,2606,4,4,4,14,22,86,781,26489,521,483212339,523,6712377610196059013123]),(52,[4,4,6,6,6,6,10,142,614,9874,4,4,6,6,26,4,10,10,26,58,2234,525,21055451,525,9853951069,535,1717850111270754954421]),(16,[4,22,34,4,4,10,4,866,11962,519,5179547,777,103590941,4,4,6,6,26,62,74,82,106,218,533,127143890173,1803,4925937254307724324583])] block992 (by decide)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem block1000 : Covered 1000 := advance
  [(114,[4,454,4,4,4,4,4,6,14,346,1297,116257,4,4,10,12734,2823,63671,1285,127343,4,4,4,38,386,3022,781,44326697,523,297930806827949956139]),(67,[4,4,4,22,4,6,6,26,6098,3595,713467,4,4,4,6,818,15746,4,502,998,519,250499,1807,19358905402633,781,1215450734159231557769]),(6,[4,4,10,14,4,4,14,4,21382,1285,21383,519,299363,1285,598727,4,4,6,22,38,4,34,94,194,446,1954,525,33771312227,1549,84698451065317,525,7099574931537767204261]),(83,[4,4,6,4,4,6,206,1282,523,792277,4,4,4,4,4,4,4,4,34,3386,787,3683969,4,6,6,14,74,74,134,783,11557099,1287,85151988891863,523,809567547639342504613])] block996 (by decide)

end PartitionCounts

theorem OMA.solution : OMA.R_oeis_a232504_R1.H1 := fun n hn hb => PartitionCounts.block1000 n (by omega) hb hn
