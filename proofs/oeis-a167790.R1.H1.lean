import OMAReductions.R_oeis_a167790_R1

namespace PrimePrefixCertificate

open OMA.S_oeis_a167790

noncomputable def state (x : ℕ) : ℕ × ℕ :=
  (Nat.count Nat.Prime x, primePrefixSum (Nat.count Nat.Prime x))

def trialDivisors : List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
   97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,
   283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397]

def testPrime (x : ℕ) : Bool :=
  if x < 160000 then decide (2 ≤ x) &&
    trialDivisors.all (fun d => x == d || x % d != 0)
  else decide x.Prime

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem divisor_table : ∀ p : Fin 401, p.val.Prime → p.val ∈ trialDivisors := by decide

theorem testPrime_correct (x : ℕ) : testPrime x = true ↔ x.Prime := by
  by_cases hx : x < 160000
  · simp only [testPrime, if_pos hx, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨hl,ht⟩
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
      have hb : x.minFac < 401 := by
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
def tick (x : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  if testPrime x then (s.1 + 1, s.2 + x) else s

theorem state_zero : state 0 = (0,0) := by simp [state, primePrefixSum]

theorem state_succ (x : ℕ) : state (x+1) = tick x (state x) := by
  by_cases hp : x.Prime
  · simp [state, tick, Nat.count_succ, testPrime_correct, hp, primePrefixSum, Finset.sum_range_succ, prime,
      Nat.nth_count hp]
  · simp [state, tick, Nat.count_succ, testPrime_correct, hp]

def scan (lo : ℕ) (s : ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => s
  | k+1 => tick (lo+k) (scan lo s k)

theorem block (lo k : ℕ) : state (lo+k) = scan lo (state lo) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, state_succ, ih]; rfl



theorem link {lo c s c' s' : ℕ} (size : ℕ) (h : state lo = (c,s))
    (hscan : scan lo (c,s) size = (c',s')) : state (lo+size) = (c',s') := by
  rw [block, h, hscan]

def Good (n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ prime n ∣ primePrefixSum k ∧ prime n < primePrefixSum k

def Covered (n : ℕ) : Prop := ∀ j, 1 ≤ j → j ≤ n → Good j

theorem covered_zero : Covered 0 := by intro j h h'; omega

theorem extend {n : ℕ} (h : Covered n) (hh : Good (n+1)) : Covered (n+1) := by
  intro j hj hle
  by_cases he : j=n+1
  · exact he ▸ hh
  · exact h j hj (by omega)

theorem entry {p x n k before total : ℕ} (hc : state p = (n,before))
    (hs : state x = (k,total)) (hp : p.Prime) (hk : 0 < k)
    (hd : p ∣ total) (hlt : p < total) : Good (n+1) := by
  have count : Nat.count Nat.Prime p = n := congrArg Prod.fst hc
  have he : prime (n+1) = p := by simp [prime, ← count, Nat.nth_count hp]
  have sum : primePrefixSum k = total := by
    have hc' : Nat.count Nat.Prime x = k := congrArg Prod.fst hs
    have hs' : primePrefixSum (Nat.count Nat.Prime x) = total := congrArg Prod.snd hs
    rwa [hc'] at hs'
  exact ⟨k,hk,by simpa [he,sum] using hd,by simpa [he,sum] using hlt⟩

set_option maxRecDepth 8192 in
theorem r2 : state 2 = (0,0) := link 2 state_zero (by decide)
set_option maxRecDepth 8192 in
theorem r3 : state 3 = (1,2) := link 1 r2 (by decide)
set_option maxRecDepth 8192 in
theorem r5 : state 5 = (2,5) := link 2 r3 (by decide)
set_option maxRecDepth 8192 in
theorem r6 : state 6 = (3,10) := link 1 r5 (by decide)
set_option maxRecDepth 8192 in
theorem r7 : state 7 = (3,10) := link 1 r6 (by decide)
set_option maxRecDepth 8192 in
theorem r11 : state 11 = (4,17) := link 4 r7 (by decide)
set_option maxRecDepth 8192 in
theorem r12 : state 12 = (5,28) := link 1 r11 (by decide)
set_option maxRecDepth 8192 in
theorem r13 : state 13 = (5,28) := link 1 r12 (by decide)
set_option maxRecDepth 8192 in
theorem r17 : state 17 = (6,41) := link 4 r13 (by decide)
set_option maxRecDepth 8192 in
theorem r18 : state 18 = (7,58) := link 1 r17 (by decide)
set_option maxRecDepth 8192 in
theorem r19 : state 19 = (7,58) := link 1 r18 (by decide)
set_option maxRecDepth 8192 in
theorem r20 : state 20 = (8,77) := link 1 r19 (by decide)
set_option maxRecDepth 8192 in
theorem r23 : state 23 = (8,77) := link 3 r20 (by decide)
set_option maxRecDepth 8192 in
theorem r29 : state 29 = (9,100) := link 6 r23 (by decide)
set_option maxRecDepth 8192 in
theorem r30 : state 30 = (10,129) := link 1 r29 (by decide)
set_option maxRecDepth 8192 in
theorem r31 : state 31 = (10,129) := link 1 r30 (by decide)
set_option maxRecDepth 8192 in
theorem r37 : state 37 = (11,160) := link 6 r31 (by decide)
set_option maxRecDepth 8192 in
theorem r41 : state 41 = (12,197) := link 4 r37 (by decide)
set_option maxRecDepth 8192 in
theorem r42 : state 42 = (13,238) := link 1 r41 (by decide)
set_option maxRecDepth 8192 in
theorem r43 : state 43 = (13,238) := link 1 r42 (by decide)
set_option maxRecDepth 8192 in
theorem r47 : state 47 = (14,281) := link 4 r43 (by decide)
set_option maxRecDepth 8192 in
theorem r48 : state 48 = (15,328) := link 1 r47 (by decide)
set_option maxRecDepth 8192 in
theorem r53 : state 53 = (15,328) := link 5 r48 (by decide)
set_option maxRecDepth 8192 in
theorem r54 : state 54 = (16,381) := link 1 r53 (by decide)
set_option maxRecDepth 8192 in
theorem r59 : state 59 = (16,381) := link 5 r54 (by decide)
set_option maxRecDepth 8192 in
theorem r61 : state 61 = (17,440) := link 2 r59 (by decide)
set_option maxRecDepth 8192 in
theorem r62 : state 62 = (18,501) := link 1 r61 (by decide)
set_option maxRecDepth 8192 in
theorem r67 : state 67 = (18,501) := link 5 r62 (by decide)
set_option maxRecDepth 8192 in
theorem r68 : state 68 = (19,568) := link 1 r67 (by decide)
set_option maxRecDepth 8192 in
theorem r71 : state 71 = (19,568) := link 3 r68 (by decide)
set_option maxRecDepth 8192 in
theorem r73 : state 73 = (20,639) := link 2 r71 (by decide)
set_option maxRecDepth 8192 in
theorem r74 : state 74 = (21,712) := link 1 r73 (by decide)
set_option maxRecDepth 8192 in
theorem r79 : state 79 = (21,712) := link 5 r74 (by decide)
set_option maxRecDepth 8192 in
theorem r80 : state 80 = (22,791) := link 1 r79 (by decide)
set_option maxRecDepth 8192 in
theorem r83 : state 83 = (22,791) := link 3 r80 (by decide)
set_option maxRecDepth 8192 in
theorem r84 : state 84 = (23,874) := link 1 r83 (by decide)
set_option maxRecDepth 8192 in
theorem r89 : state 89 = (23,874) := link 5 r84 (by decide)
set_option maxRecDepth 8192 in
theorem r90 : state 90 = (24,963) := link 1 r89 (by decide)
set_option maxRecDepth 8192 in
theorem r96 : state 96 = (24,963) := link 6 r90 (by decide)
set_option maxRecDepth 8192 in
theorem r97 : state 97 = (24,963) := link 1 r96 (by decide)
set_option maxRecDepth 8192 in
theorem r98 : state 98 = (25,1060) := link 1 r97 (by decide)
set_option maxRecDepth 8192 in
theorem r101 : state 101 = (25,1060) := link 3 r98 (by decide)
set_option maxRecDepth 8192 in
theorem r103 : state 103 = (26,1161) := link 2 r101 (by decide)
set_option maxRecDepth 8192 in
theorem r104 : state 104 = (27,1264) := link 1 r103 (by decide)
set_option maxRecDepth 8192 in
theorem r107 : state 107 = (27,1264) := link 3 r104 (by decide)
set_option maxRecDepth 8192 in
theorem r108 : state 108 = (28,1371) := link 1 r107 (by decide)
set_option maxRecDepth 8192 in
theorem r109 : state 109 = (28,1371) := link 1 r108 (by decide)
set_option maxRecDepth 8192 in
theorem r110 : state 110 = (29,1480) := link 1 r109 (by decide)
set_option maxRecDepth 8192 in
theorem r113 : state 113 = (29,1480) := link 3 r110 (by decide)
set_option maxRecDepth 8192 in
theorem r114 : state 114 = (30,1593) := link 1 r113 (by decide)
set_option maxRecDepth 8192 in
theorem r127 : state 127 = (30,1593) := link 13 r114 (by decide)
set_option maxRecDepth 8192 in
theorem r131 : state 131 = (31,1720) := link 4 r127 (by decide)
set_option maxRecDepth 8192 in
theorem r132 : state 132 = (32,1851) := link 1 r131 (by decide)
set_option maxRecDepth 8192 in
theorem r137 : state 137 = (32,1851) := link 5 r132 (by decide)
set_option maxRecDepth 8192 in
theorem r139 : state 139 = (33,1988) := link 2 r137 (by decide)
set_option maxRecDepth 8192 in
theorem r140 : state 140 = (34,2127) := link 1 r139 (by decide)
set_option maxRecDepth 8192 in
theorem r149 : state 149 = (34,2127) := link 9 r140 (by decide)
set_option maxRecDepth 8192 in
theorem r150 : state 150 = (35,2276) := link 1 r149 (by decide)
set_option maxRecDepth 8192 in
theorem r151 : state 151 = (35,2276) := link 1 r150 (by decide)
set_option maxRecDepth 8192 in
theorem r152 : state 152 = (36,2427) := link 1 r151 (by decide)
set_option maxRecDepth 8192 in
theorem r157 : state 157 = (36,2427) := link 5 r152 (by decide)
set_option maxRecDepth 8192 in
theorem r163 : state 163 = (37,2584) := link 6 r157 (by decide)
set_option maxRecDepth 8192 in
theorem r164 : state 164 = (38,2747) := link 1 r163 (by decide)
set_option maxRecDepth 8192 in
theorem r167 : state 167 = (38,2747) := link 3 r164 (by decide)
set_option maxRecDepth 8192 in
theorem r168 : state 168 = (39,2914) := link 1 r167 (by decide)
set_option maxRecDepth 8192 in
theorem r173 : state 173 = (39,2914) := link 5 r168 (by decide)
set_option maxRecDepth 8192 in
theorem r179 : state 179 = (40,3087) := link 6 r173 (by decide)
set_option maxRecDepth 8192 in
theorem r181 : state 181 = (41,3266) := link 2 r179 (by decide)
set_option maxRecDepth 8192 in
theorem r182 : state 182 = (42,3447) := link 1 r181 (by decide)
set_option maxRecDepth 8192 in
theorem r191 : state 191 = (42,3447) := link 9 r182 (by decide)
set_option maxRecDepth 8192 in
theorem r192 : state 192 = (43,3638) := link 1 r191 (by decide)
set_option maxRecDepth 8192 in
theorem r193 : state 193 = (43,3638) := link 1 r192 (by decide)
set_option maxRecDepth 8192 in
theorem r194 : state 194 = (44,3831) := link 1 r193 (by decide)
set_option maxRecDepth 8192 in
theorem r197 : state 197 = (44,3831) := link 3 r194 (by decide)
set_option maxRecDepth 8192 in
theorem r199 : state 199 = (45,4028) := link 2 r197 (by decide)
set_option maxRecDepth 8192 in
theorem r200 : state 200 = (46,4227) := link 1 r199 (by decide)
set_option maxRecDepth 8192 in
theorem r211 : state 211 = (46,4227) := link 11 r200 (by decide)
set_option maxRecDepth 8192 in
theorem r212 : state 212 = (47,4438) := link 1 r211 (by decide)
set_option maxRecDepth 8192 in
theorem r223 : state 223 = (47,4438) := link 11 r212 (by decide)
set_option maxRecDepth 8192 in
theorem r227 : state 227 = (48,4661) := link 4 r223 (by decide)
set_option maxRecDepth 8192 in
theorem r228 : state 228 = (49,4888) := link 1 r227 (by decide)
set_option maxRecDepth 8192 in
theorem r229 : state 229 = (49,4888) := link 1 r228 (by decide)
set_option maxRecDepth 8192 in
theorem r233 : state 233 = (50,5117) := link 4 r229 (by decide)
set_option maxRecDepth 8192 in
theorem r239 : state 239 = (51,5350) := link 6 r233 (by decide)
set_option maxRecDepth 8192 in
theorem r241 : state 241 = (52,5589) := link 2 r239 (by decide)
set_option maxRecDepth 8192 in
theorem r251 : state 251 = (53,5830) := link 10 r241 (by decide)
set_option maxRecDepth 8192 in
theorem r252 : state 252 = (54,6081) := link 1 r251 (by decide)
set_option maxRecDepth 8192 in
theorem r257 : state 257 = (54,6081) := link 5 r252 (by decide)
set_option maxRecDepth 8192 in
theorem r258 : state 258 = (55,6338) := link 1 r257 (by decide)
set_option maxRecDepth 8192 in
theorem r263 : state 263 = (55,6338) := link 5 r258 (by decide)
set_option maxRecDepth 8192 in
theorem r269 : state 269 = (56,6601) := link 6 r263 (by decide)
set_option maxRecDepth 8192 in
theorem r270 : state 270 = (57,6870) := link 1 r269 (by decide)
set_option maxRecDepth 8192 in
theorem r271 : state 271 = (57,6870) := link 1 r270 (by decide)
set_option maxRecDepth 8192 in
theorem r272 : state 272 = (58,7141) := link 1 r271 (by decide)
set_option maxRecDepth 8192 in
theorem r277 : state 277 = (58,7141) := link 5 r272 (by decide)
set_option maxRecDepth 8192 in
theorem r281 : state 281 = (59,7418) := link 4 r277 (by decide)
set_option maxRecDepth 8192 in
theorem r283 : state 283 = (60,7699) := link 2 r281 (by decide)
set_option maxRecDepth 8192 in
theorem r284 : state 284 = (61,7982) := link 1 r283 (by decide)
set_option maxRecDepth 8192 in
theorem r288 : state 288 = (61,7982) := link 4 r284 (by decide)
set_option maxRecDepth 8192 in
theorem r293 : state 293 = (61,7982) := link 5 r288 (by decide)
set_option maxRecDepth 8192 in
theorem r294 : state 294 = (62,8275) := link 1 r293 (by decide)
set_option maxRecDepth 8192 in
theorem r307 : state 307 = (62,8275) := link 13 r294 (by decide)
set_option maxRecDepth 8192 in
theorem r308 : state 308 = (63,8582) := link 1 r307 (by decide)
set_option maxRecDepth 8192 in
theorem r311 : state 311 = (63,8582) := link 3 r308 (by decide)
set_option maxRecDepth 8192 in
theorem r313 : state 313 = (64,8893) := link 2 r311 (by decide)
set_option maxRecDepth 8192 in
theorem r317 : state 317 = (65,9206) := link 4 r313 (by decide)
set_option maxRecDepth 8192 in
theorem r331 : state 331 = (66,9523) := link 14 r317 (by decide)
set_option maxRecDepth 8192 in
theorem r332 : state 332 = (67,9854) := link 1 r331 (by decide)
set_option maxRecDepth 8192 in
theorem r337 : state 337 = (67,9854) := link 5 r332 (by decide)
set_option maxRecDepth 8192 in
theorem r347 : state 347 = (68,10191) := link 10 r337 (by decide)
set_option maxRecDepth 8192 in
theorem r348 : state 348 = (69,10538) := link 1 r347 (by decide)
set_option maxRecDepth 8192 in
theorem r349 : state 349 = (69,10538) := link 1 r348 (by decide)
set_option maxRecDepth 8192 in
theorem r350 : state 350 = (70,10887) := link 1 r349 (by decide)
set_option maxRecDepth 8192 in
theorem r353 : state 353 = (70,10887) := link 3 r350 (by decide)
set_option maxRecDepth 8192 in
theorem r354 : state 354 = (71,11240) := link 1 r353 (by decide)
set_option maxRecDepth 8192 in
theorem r359 : state 359 = (71,11240) := link 5 r354 (by decide)
set_option maxRecDepth 8192 in
theorem r360 : state 360 = (72,11599) := link 1 r359 (by decide)
set_option maxRecDepth 8192 in
theorem r367 : state 367 = (72,11599) := link 7 r360 (by decide)
set_option maxRecDepth 8192 in
theorem r373 : state 373 = (73,11966) := link 6 r367 (by decide)
set_option maxRecDepth 8192 in
theorem r379 : state 379 = (74,12339) := link 6 r373 (by decide)
set_option maxRecDepth 8192 in
theorem r383 : state 383 = (75,12718) := link 4 r379 (by decide)
set_option maxRecDepth 8192 in
theorem r384 : state 384 = (76,13101) := link 1 r383 (by decide)
set_option maxRecDepth 8192 in
theorem r389 : state 389 = (76,13101) := link 5 r384 (by decide)
set_option maxRecDepth 8192 in
theorem r397 : state 397 = (77,13490) := link 8 r389 (by decide)
set_option maxRecDepth 8192 in
theorem r398 : state 398 = (78,13887) := link 1 r397 (by decide)
set_option maxRecDepth 8192 in
theorem r401 : state 401 = (78,13887) := link 3 r398 (by decide)
set_option maxRecDepth 8192 in
theorem r409 : state 409 = (79,14288) := link 8 r401 (by decide)
set_option maxRecDepth 8192 in
theorem r419 : state 419 = (80,14697) := link 10 r409 (by decide)
set_option maxRecDepth 8192 in
theorem r421 : state 421 = (81,15116) := link 2 r419 (by decide)
set_option maxRecDepth 8192 in
theorem r431 : state 431 = (82,15537) := link 10 r421 (by decide)
set_option maxRecDepth 8192 in
theorem r432 : state 432 = (83,15968) := link 1 r431 (by decide)
set_option maxRecDepth 8192 in
theorem r433 : state 433 = (83,15968) := link 1 r432 (by decide)
set_option maxRecDepth 8192 in
theorem r439 : state 439 = (84,16401) := link 6 r433 (by decide)
set_option maxRecDepth 8192 in
theorem r440 : state 440 = (85,16840) := link 1 r439 (by decide)
set_option maxRecDepth 8192 in
theorem r443 : state 443 = (85,16840) := link 3 r440 (by decide)
set_option maxRecDepth 8192 in
theorem r444 : state 444 = (86,17283) := link 1 r443 (by decide)
set_option maxRecDepth 8192 in
theorem r449 : state 449 = (86,17283) := link 5 r444 (by decide)
set_option maxRecDepth 8192 in
theorem r457 : state 457 = (87,17732) := link 8 r449 (by decide)
set_option maxRecDepth 8192 in
theorem r461 : state 461 = (88,18189) := link 4 r457 (by decide)
set_option maxRecDepth 8192 in
theorem r462 : state 462 = (89,18650) := link 1 r461 (by decide)
set_option maxRecDepth 8192 in
theorem r463 : state 463 = (89,18650) := link 1 r462 (by decide)
set_option maxRecDepth 8192 in
theorem r464 : state 464 = (90,19113) := link 1 r463 (by decide)
set_option maxRecDepth 8192 in
theorem r467 : state 467 = (90,19113) := link 3 r464 (by decide)
set_option maxRecDepth 8192 in
theorem r479 : state 479 = (91,19580) := link 12 r467 (by decide)
set_option maxRecDepth 8192 in
theorem r480 : state 480 = (92,20059) := link 1 r479 (by decide)
set_option maxRecDepth 8192 in
theorem r487 : state 487 = (92,20059) := link 7 r480 (by decide)
set_option maxRecDepth 8192 in
theorem r491 : state 491 = (93,20546) := link 4 r487 (by decide)
set_option maxRecDepth 8192 in
theorem r492 : state 492 = (94,21037) := link 1 r491 (by decide)
set_option maxRecDepth 8192 in
theorem r499 : state 499 = (94,21037) := link 7 r492 (by decide)
set_option maxRecDepth 8192 in
theorem r500 : state 500 = (95,21536) := link 1 r499 (by decide)
set_option maxRecDepth 8192 in
theorem r503 : state 503 = (95,21536) := link 3 r500 (by decide)
set_option maxRecDepth 8192 in
theorem r509 : state 509 = (96,22039) := link 6 r503 (by decide)
set_option maxRecDepth 8192 in
theorem r510 : state 510 = (97,22548) := link 1 r509 (by decide)
set_option maxRecDepth 8192 in
theorem r521 : state 521 = (97,22548) := link 11 r510 (by decide)
set_option maxRecDepth 8192 in
theorem r523 : state 523 = (98,23069) := link 2 r521 (by decide)
set_option maxRecDepth 8192 in
theorem r524 : state 524 = (99,23592) := link 1 r523 (by decide)
set_option maxRecDepth 8192 in
theorem r541 : state 541 = (99,23592) := link 17 r524 (by decide)
set_option maxRecDepth 8192 in
theorem r547 : state 547 = (100,24133) := link 6 r541 (by decide)
set_option maxRecDepth 8192 in
theorem r557 : state 557 = (101,24680) := link 10 r547 (by decide)
set_option maxRecDepth 8192 in
theorem r563 : state 563 = (102,25237) := link 6 r557 (by decide)
set_option maxRecDepth 8192 in
theorem r569 : state 569 = (103,25800) := link 6 r563 (by decide)
set_option maxRecDepth 8192 in
theorem r571 : state 571 = (104,26369) := link 2 r569 (by decide)
set_option maxRecDepth 8192 in
theorem r572 : state 572 = (105,26940) := link 1 r571 (by decide)
set_option maxRecDepth 8192 in
theorem r576 : state 576 = (105,26940) := link 4 r572 (by decide)
set_option maxRecDepth 8192 in
theorem r577 : state 577 = (105,26940) := link 1 r576 (by decide)
set_option maxRecDepth 8192 in
theorem r587 : state 587 = (106,27517) := link 10 r577 (by decide)
set_option maxRecDepth 8192 in
theorem r588 : state 588 = (107,28104) := link 1 r587 (by decide)
set_option maxRecDepth 8192 in
theorem r593 : state 593 = (107,28104) := link 5 r588 (by decide)
set_option maxRecDepth 8192 in
theorem r599 : state 599 = (108,28697) := link 6 r593 (by decide)
set_option maxRecDepth 8192 in
theorem r600 : state 600 = (109,29296) := link 1 r599 (by decide)
set_option maxRecDepth 8192 in
theorem r601 : state 601 = (109,29296) := link 1 r600 (by decide)
set_option maxRecDepth 8192 in
theorem r607 : state 607 = (110,29897) := link 6 r601 (by decide)
set_option maxRecDepth 8192 in
theorem r613 : state 613 = (111,30504) := link 6 r607 (by decide)
set_option maxRecDepth 8192 in
theorem r617 : state 617 = (112,31117) := link 4 r613 (by decide)
set_option maxRecDepth 8192 in
theorem r619 : state 619 = (113,31734) := link 2 r617 (by decide)
set_option maxRecDepth 8192 in
theorem r631 : state 631 = (114,32353) := link 12 r619 (by decide)
set_option maxRecDepth 8192 in
theorem r641 : state 641 = (115,32984) := link 10 r631 (by decide)
set_option maxRecDepth 8192 in
theorem r642 : state 642 = (116,33625) := link 1 r641 (by decide)
set_option maxRecDepth 8192 in
theorem r643 : state 643 = (116,33625) := link 1 r642 (by decide)
set_option maxRecDepth 8192 in
theorem r644 : state 644 = (117,34268) := link 1 r643 (by decide)
set_option maxRecDepth 8192 in
theorem r647 : state 647 = (117,34268) := link 3 r644 (by decide)
set_option maxRecDepth 8192 in
theorem r653 : state 653 = (118,34915) := link 6 r647 (by decide)
set_option maxRecDepth 8192 in
theorem r659 : state 659 = (119,35568) := link 6 r653 (by decide)
set_option maxRecDepth 8192 in
theorem r660 : state 660 = (120,36227) := link 1 r659 (by decide)
set_option maxRecDepth 8192 in
theorem r661 : state 661 = (120,36227) := link 1 r660 (by decide)
set_option maxRecDepth 8192 in
theorem r672 : state 672 = (121,36888) := link 11 r661 (by decide)
set_option maxRecDepth 8192 in
theorem r673 : state 673 = (121,36888) := link 1 r672 (by decide)
set_option maxRecDepth 8192 in
theorem r677 : state 677 = (122,37561) := link 4 r673 (by decide)
set_option maxRecDepth 8192 in
theorem r683 : state 683 = (123,38238) := link 6 r677 (by decide)
set_option maxRecDepth 8192 in
theorem r691 : state 691 = (124,38921) := link 8 r683 (by decide)
set_option maxRecDepth 8192 in
theorem r692 : state 692 = (125,39612) := link 1 r691 (by decide)
set_option maxRecDepth 8192 in
theorem r701 : state 701 = (125,39612) := link 9 r692 (by decide)
set_option maxRecDepth 8192 in
theorem r702 : state 702 = (126,40313) := link 1 r701 (by decide)
set_option maxRecDepth 8192 in
theorem r709 : state 709 = (126,40313) := link 7 r702 (by decide)
set_option maxRecDepth 8192 in
theorem r719 : state 719 = (127,41022) := link 10 r709 (by decide)
set_option maxRecDepth 8192 in
theorem r727 : state 727 = (128,41741) := link 8 r719 (by decide)
set_option maxRecDepth 8192 in
theorem r728 : state 728 = (129,42468) := link 1 r727 (by decide)
set_option maxRecDepth 8192 in
theorem r733 : state 733 = (129,42468) := link 5 r728 (by decide)
set_option maxRecDepth 8192 in
theorem r739 : state 739 = (130,43201) := link 6 r733 (by decide)
set_option maxRecDepth 8192 in
theorem r743 : state 743 = (131,43940) := link 4 r739 (by decide)
set_option maxRecDepth 8192 in
theorem r751 : state 751 = (132,44683) := link 8 r743 (by decide)
set_option maxRecDepth 8192 in
theorem r757 : state 757 = (133,45434) := link 6 r751 (by decide)
set_option maxRecDepth 8192 in
theorem r758 : state 758 = (134,46191) := link 1 r757 (by decide)
set_option maxRecDepth 8192 in
theorem r761 : state 761 = (134,46191) := link 3 r758 (by decide)
set_option maxRecDepth 8192 in
theorem r768 : state 768 = (135,46952) := link 7 r761 (by decide)
set_option maxRecDepth 8192 in
theorem r769 : state 769 = (135,46952) := link 1 r768 (by decide)
set_option maxRecDepth 8192 in
theorem r773 : state 773 = (136,47721) := link 4 r769 (by decide)
set_option maxRecDepth 8192 in
theorem r787 : state 787 = (137,48494) := link 14 r773 (by decide)
set_option maxRecDepth 8192 in
theorem r797 : state 797 = (138,49281) := link 10 r787 (by decide)
set_option maxRecDepth 8192 in
theorem r798 : state 798 = (139,50078) := link 1 r797 (by decide)
set_option maxRecDepth 8192 in
theorem r809 : state 809 = (139,50078) := link 11 r798 (by decide)
set_option maxRecDepth 8192 in
theorem r810 : state 810 = (140,50887) := link 1 r809 (by decide)
set_option maxRecDepth 8192 in
theorem r811 : state 811 = (140,50887) := link 1 r810 (by decide)
set_option maxRecDepth 8192 in
theorem r821 : state 821 = (141,51698) := link 10 r811 (by decide)
set_option maxRecDepth 8192 in
theorem r822 : state 822 = (142,52519) := link 1 r821 (by decide)
set_option maxRecDepth 8192 in
theorem r823 : state 823 = (142,52519) := link 1 r822 (by decide)
set_option maxRecDepth 8192 in
theorem r824 : state 824 = (143,53342) := link 1 r823 (by decide)
set_option maxRecDepth 8192 in
theorem r827 : state 827 = (143,53342) := link 3 r824 (by decide)
set_option maxRecDepth 8192 in
theorem r828 : state 828 = (144,54169) := link 1 r827 (by decide)
set_option maxRecDepth 8192 in
theorem r829 : state 829 = (144,54169) := link 1 r828 (by decide)
set_option maxRecDepth 8192 in
theorem r830 : state 830 = (145,54998) := link 1 r829 (by decide)
set_option maxRecDepth 8192 in
theorem r839 : state 839 = (145,54998) := link 9 r830 (by decide)
set_option maxRecDepth 8192 in
theorem r853 : state 853 = (146,55837) := link 14 r839 (by decide)
set_option maxRecDepth 8192 in
theorem r857 : state 857 = (147,56690) := link 4 r853 (by decide)
set_option maxRecDepth 8192 in
theorem r859 : state 859 = (148,57547) := link 2 r857 (by decide)
set_option maxRecDepth 8192 in
theorem r863 : state 863 = (149,58406) := link 4 r859 (by decide)
set_option maxRecDepth 8192 in
theorem r864 : state 864 = (150,59269) := link 1 r863 (by decide)
set_option maxRecDepth 8192 in
theorem r877 : state 877 = (150,59269) := link 13 r864 (by decide)
set_option maxRecDepth 8192 in
theorem r878 : state 878 = (151,60146) := link 1 r877 (by decide)
set_option maxRecDepth 8192 in
theorem r881 : state 881 = (151,60146) := link 3 r878 (by decide)
set_option maxRecDepth 8192 in
theorem r883 : state 883 = (152,61027) := link 2 r881 (by decide)
set_option maxRecDepth 8192 in
theorem r887 : state 887 = (153,61910) := link 4 r883 (by decide)
set_option maxRecDepth 8192 in
theorem r907 : state 907 = (154,62797) := link 20 r887 (by decide)
set_option maxRecDepth 8192 in
theorem r911 : state 911 = (155,63704) := link 4 r907 (by decide)
set_option maxRecDepth 8192 in
theorem r919 : state 919 = (156,64615) := link 8 r911 (by decide)
set_option maxRecDepth 8192 in
theorem r929 : state 929 = (157,65534) := link 10 r919 (by decide)
set_option maxRecDepth 8192 in
theorem r937 : state 937 = (158,66463) := link 8 r929 (by decide)
set_option maxRecDepth 8192 in
theorem r941 : state 941 = (159,67400) := link 4 r937 (by decide)
set_option maxRecDepth 8192 in
theorem r942 : state 942 = (160,68341) := link 1 r941 (by decide)
set_option maxRecDepth 8192 in
theorem r947 : state 947 = (160,68341) := link 5 r942 (by decide)
set_option maxRecDepth 8192 in
theorem r948 : state 948 = (161,69288) := link 1 r947 (by decide)
set_option maxRecDepth 8192 in
theorem r953 : state 953 = (161,69288) := link 5 r948 (by decide)
set_option maxRecDepth 8192 in
theorem r960 : state 960 = (162,70241) := link 7 r953 (by decide)
set_option maxRecDepth 8192 in
theorem r967 : state 967 = (162,70241) := link 7 r960 (by decide)
set_option maxRecDepth 8192 in
theorem r971 : state 971 = (163,71208) := link 4 r967 (by decide)
set_option maxRecDepth 8192 in
theorem r972 : state 972 = (164,72179) := link 1 r971 (by decide)
set_option maxRecDepth 8192 in
theorem r977 : state 977 = (164,72179) := link 5 r972 (by decide)
set_option maxRecDepth 8192 in
theorem r983 : state 983 = (165,73156) := link 6 r977 (by decide)
set_option maxRecDepth 8192 in
theorem r984 : state 984 = (166,74139) := link 1 r983 (by decide)
set_option maxRecDepth 8192 in
theorem r991 : state 991 = (166,74139) := link 7 r984 (by decide)
set_option maxRecDepth 8192 in
theorem r992 : state 992 = (167,75130) := link 1 r991 (by decide)
set_option maxRecDepth 8192 in
theorem r997 : state 997 = (167,75130) := link 5 r992 (by decide)
set_option maxRecDepth 8192 in
theorem r998 : state 998 = (168,76127) := link 1 r997 (by decide)
set_option maxRecDepth 8192 in
theorem r1009 : state 1009 = (168,76127) := link 11 r998 (by decide)
set_option maxRecDepth 8192 in
theorem r1010 : state 1010 = (169,77136) := link 1 r1009 (by decide)
set_option maxRecDepth 8192 in
theorem r1013 : state 1013 = (169,77136) := link 3 r1010 (by decide)
set_option maxRecDepth 8192 in
theorem r1019 : state 1019 = (170,78149) := link 6 r1013 (by decide)
set_option maxRecDepth 8192 in
theorem r1020 : state 1020 = (171,79168) := link 1 r1019 (by decide)
set_option maxRecDepth 8192 in
theorem r1021 : state 1021 = (171,79168) := link 1 r1020 (by decide)
set_option maxRecDepth 8192 in
theorem r1031 : state 1031 = (172,80189) := link 10 r1021 (by decide)
set_option maxRecDepth 8192 in
theorem r1032 : state 1032 = (173,81220) := link 1 r1031 (by decide)
set_option maxRecDepth 8192 in
theorem r1033 : state 1033 = (173,81220) := link 1 r1032 (by decide)
set_option maxRecDepth 8192 in
theorem r1034 : state 1034 = (174,82253) := link 1 r1033 (by decide)
set_option maxRecDepth 8192 in
theorem r1039 : state 1039 = (174,82253) := link 5 r1034 (by decide)
set_option maxRecDepth 8192 in
theorem r1040 : state 1040 = (175,83292) := link 1 r1039 (by decide)
set_option maxRecDepth 8192 in
theorem r1049 : state 1049 = (175,83292) := link 9 r1040 (by decide)
set_option maxRecDepth 8192 in
theorem r1051 : state 1051 = (176,84341) := link 2 r1049 (by decide)
set_option maxRecDepth 8192 in
theorem r1052 : state 1052 = (177,85392) := link 1 r1051 (by decide)
set_option maxRecDepth 8192 in
theorem r1056 : state 1056 = (177,85392) := link 4 r1052 (by decide)
set_option maxRecDepth 8192 in
theorem r1061 : state 1061 = (177,85392) := link 5 r1056 (by decide)
set_option maxRecDepth 8192 in
theorem r1063 : state 1063 = (178,86453) := link 2 r1061 (by decide)
set_option maxRecDepth 8192 in
theorem r1069 : state 1069 = (179,87516) := link 6 r1063 (by decide)
set_option maxRecDepth 8192 in
theorem r1070 : state 1070 = (180,88585) := link 1 r1069 (by decide)
set_option maxRecDepth 8192 in
theorem r1087 : state 1087 = (180,88585) := link 17 r1070 (by decide)
set_option maxRecDepth 8192 in
theorem r1088 : state 1088 = (181,89672) := link 1 r1087 (by decide)
set_option maxRecDepth 8192 in
theorem r1091 : state 1091 = (181,89672) := link 3 r1088 (by decide)
set_option maxRecDepth 8192 in
theorem r1093 : state 1093 = (182,90763) := link 2 r1091 (by decide)
set_option maxRecDepth 8192 in
theorem r1097 : state 1097 = (183,91856) := link 4 r1093 (by decide)
set_option maxRecDepth 8192 in
theorem r1098 : state 1098 = (184,92953) := link 1 r1097 (by decide)
set_option maxRecDepth 8192 in
theorem r1103 : state 1103 = (184,92953) := link 5 r1098 (by decide)
set_option maxRecDepth 8192 in
theorem r1109 : state 1109 = (185,94056) := link 6 r1103 (by decide)
set_option maxRecDepth 8192 in
theorem r1110 : state 1110 = (186,95165) := link 1 r1109 (by decide)
set_option maxRecDepth 8192 in
theorem r1117 : state 1117 = (186,95165) := link 7 r1110 (by decide)
set_option maxRecDepth 8192 in
theorem r1118 : state 1118 = (187,96282) := link 1 r1117 (by decide)
set_option maxRecDepth 8192 in
theorem r1123 : state 1123 = (187,96282) := link 5 r1118 (by decide)
set_option maxRecDepth 8192 in
theorem r1129 : state 1129 = (188,97405) := link 6 r1123 (by decide)
set_option maxRecDepth 8192 in
theorem r1130 : state 1130 = (189,98534) := link 1 r1129 (by decide)
set_option maxRecDepth 8192 in
theorem r1151 : state 1151 = (189,98534) := link 21 r1130 (by decide)
set_option maxRecDepth 8192 in
theorem r1152 : state 1152 = (190,99685) := link 1 r1151 (by decide)
set_option maxRecDepth 8192 in
theorem r1153 : state 1153 = (190,99685) := link 1 r1152 (by decide)
set_option maxRecDepth 8192 in
theorem r1163 : state 1163 = (191,100838) := link 10 r1153 (by decide)
set_option maxRecDepth 8192 in
theorem r1171 : state 1171 = (192,102001) := link 8 r1163 (by decide)
set_option maxRecDepth 8192 in
theorem r1181 : state 1181 = (193,103172) := link 10 r1171 (by decide)
set_option maxRecDepth 8192 in
theorem r1182 : state 1182 = (194,104353) := link 1 r1181 (by decide)
set_option maxRecDepth 8192 in
theorem r1187 : state 1187 = (194,104353) := link 5 r1182 (by decide)
set_option maxRecDepth 8192 in
theorem r1188 : state 1188 = (195,105540) := link 1 r1187 (by decide)
set_option maxRecDepth 8192 in
theorem r1193 : state 1193 = (195,105540) := link 5 r1188 (by decide)
set_option maxRecDepth 8192 in
theorem r1194 : state 1194 = (196,106733) := link 1 r1193 (by decide)
set_option maxRecDepth 8192 in
theorem r1201 : state 1201 = (196,106733) := link 7 r1194 (by decide)
set_option maxRecDepth 8192 in
theorem r1213 : state 1213 = (197,107934) := link 12 r1201 (by decide)
set_option maxRecDepth 8192 in
theorem r1217 : state 1217 = (198,109147) := link 4 r1213 (by decide)
set_option maxRecDepth 8192 in
theorem r1218 : state 1218 = (199,110364) := link 1 r1217 (by decide)
set_option maxRecDepth 8192 in
theorem r1223 : state 1223 = (199,110364) := link 5 r1218 (by decide)
set_option maxRecDepth 8192 in
theorem r1224 : state 1224 = (200,111587) := link 1 r1223 (by decide)
set_option maxRecDepth 8192 in
theorem r1229 : state 1229 = (200,111587) := link 5 r1224 (by decide)
set_option maxRecDepth 8192 in
theorem r1230 : state 1230 = (201,112816) := link 1 r1229 (by decide)
set_option maxRecDepth 8192 in
theorem r1231 : state 1231 = (201,112816) := link 1 r1230 (by decide)
set_option maxRecDepth 8192 in
theorem r1232 : state 1232 = (202,114047) := link 1 r1231 (by decide)
set_option maxRecDepth 8192 in
theorem r1237 : state 1237 = (202,114047) := link 5 r1232 (by decide)
set_option maxRecDepth 8192 in
theorem r1238 : state 1238 = (203,115284) := link 1 r1237 (by decide)
set_option maxRecDepth 8192 in
theorem r1248 : state 1248 = (203,115284) := link 10 r1238 (by decide)
set_option maxRecDepth 8192 in
theorem r1249 : state 1249 = (203,115284) := link 1 r1248 (by decide)
set_option maxRecDepth 8192 in
theorem r1259 : state 1259 = (204,116533) := link 10 r1249 (by decide)
set_option maxRecDepth 8192 in
theorem r1260 : state 1260 = (205,117792) := link 1 r1259 (by decide)
set_option maxRecDepth 8192 in
theorem r1277 : state 1277 = (205,117792) := link 17 r1260 (by decide)
set_option maxRecDepth 8192 in
theorem r1279 : state 1279 = (206,119069) := link 2 r1277 (by decide)
set_option maxRecDepth 8192 in
theorem r1280 : state 1280 = (207,120348) := link 1 r1279 (by decide)
set_option maxRecDepth 8192 in
theorem r1283 : state 1283 = (207,120348) := link 3 r1280 (by decide)
set_option maxRecDepth 8192 in
theorem r1289 : state 1289 = (208,121631) := link 6 r1283 (by decide)
set_option maxRecDepth 8192 in
theorem r1290 : state 1290 = (209,122920) := link 1 r1289 (by decide)
set_option maxRecDepth 8192 in
theorem r1291 : state 1291 = (209,122920) := link 1 r1290 (by decide)
set_option maxRecDepth 8192 in
theorem r1292 : state 1292 = (210,124211) := link 1 r1291 (by decide)
set_option maxRecDepth 8192 in
theorem r1297 : state 1297 = (210,124211) := link 5 r1292 (by decide)
set_option maxRecDepth 8192 in
theorem r1301 : state 1301 = (211,125508) := link 4 r1297 (by decide)
set_option maxRecDepth 8192 in
theorem r1302 : state 1302 = (212,126809) := link 1 r1301 (by decide)
set_option maxRecDepth 8192 in
theorem r1303 : state 1303 = (212,126809) := link 1 r1302 (by decide)
set_option maxRecDepth 8192 in
theorem r1304 : state 1304 = (213,128112) := link 1 r1303 (by decide)
set_option maxRecDepth 8192 in
theorem r1307 : state 1307 = (213,128112) := link 3 r1304 (by decide)
set_option maxRecDepth 8192 in
theorem r1319 : state 1319 = (214,129419) := link 12 r1307 (by decide)
set_option maxRecDepth 8192 in
theorem r1321 : state 1321 = (215,130738) := link 2 r1319 (by decide)
set_option maxRecDepth 8192 in
theorem r1327 : state 1327 = (216,132059) := link 6 r1321 (by decide)
set_option maxRecDepth 8192 in
theorem r1344 : state 1344 = (217,133386) := link 17 r1327 (by decide)
set_option maxRecDepth 8192 in
theorem r1361 : state 1361 = (217,133386) := link 17 r1344 (by decide)
set_option maxRecDepth 8192 in
theorem r1362 : state 1362 = (218,134747) := link 1 r1361 (by decide)
set_option maxRecDepth 8192 in
theorem r1367 : state 1367 = (218,134747) := link 5 r1362 (by decide)
set_option maxRecDepth 8192 in
theorem r1373 : state 1373 = (219,136114) := link 6 r1367 (by decide)
set_option maxRecDepth 8192 in
theorem r1381 : state 1381 = (220,137487) := link 8 r1373 (by decide)
set_option maxRecDepth 8192 in
theorem r1382 : state 1382 = (221,138868) := link 1 r1381 (by decide)
set_option maxRecDepth 8192 in
theorem r1399 : state 1399 = (221,138868) := link 17 r1382 (by decide)
set_option maxRecDepth 8192 in
theorem r1409 : state 1409 = (222,140267) := link 10 r1399 (by decide)
set_option maxRecDepth 8192 in
theorem r1423 : state 1423 = (223,141676) := link 14 r1409 (by decide)
set_option maxRecDepth 8192 in
theorem r1427 : state 1427 = (224,143099) := link 4 r1423 (by decide)
set_option maxRecDepth 8192 in
theorem r1429 : state 1429 = (225,144526) := link 2 r1427 (by decide)
set_option maxRecDepth 8192 in
theorem r1433 : state 1433 = (226,145955) := link 4 r1429 (by decide)
set_option maxRecDepth 8192 in
theorem r1439 : state 1439 = (227,147388) := link 6 r1433 (by decide)
set_option maxRecDepth 8192 in
theorem r1440 : state 1440 = (228,148827) := link 1 r1439 (by decide)
set_option maxRecDepth 8192 in
theorem r1447 : state 1447 = (228,148827) := link 7 r1440 (by decide)
set_option maxRecDepth 8192 in
theorem r1448 : state 1448 = (229,150274) := link 1 r1447 (by decide)
set_option maxRecDepth 8192 in
theorem r1451 : state 1451 = (229,150274) := link 3 r1448 (by decide)
set_option maxRecDepth 8192 in
theorem r1453 : state 1453 = (230,151725) := link 2 r1451 (by decide)
set_option maxRecDepth 8192 in
theorem r1454 : state 1454 = (231,153178) := link 1 r1453 (by decide)
set_option maxRecDepth 8192 in
theorem r1459 : state 1459 = (231,153178) := link 5 r1454 (by decide)
set_option maxRecDepth 8192 in
theorem r1471 : state 1471 = (232,154637) := link 12 r1459 (by decide)
set_option maxRecDepth 8192 in
theorem r1481 : state 1481 = (233,156108) := link 10 r1471 (by decide)
set_option maxRecDepth 8192 in
theorem r1482 : state 1482 = (234,157589) := link 1 r1481 (by decide)
set_option maxRecDepth 8192 in
theorem r1483 : state 1483 = (234,157589) := link 1 r1482 (by decide)
set_option maxRecDepth 8192 in
theorem r1487 : state 1487 = (235,159072) := link 4 r1483 (by decide)
set_option maxRecDepth 8192 in
theorem r1489 : state 1489 = (236,160559) := link 2 r1487 (by decide)
set_option maxRecDepth 8192 in
theorem r1490 : state 1490 = (237,162048) := link 1 r1489 (by decide)
set_option maxRecDepth 8192 in
theorem r1493 : state 1493 = (237,162048) := link 3 r1490 (by decide)
set_option maxRecDepth 8192 in
theorem r1499 : state 1499 = (238,163541) := link 6 r1493 (by decide)
set_option maxRecDepth 8192 in
theorem r1500 : state 1500 = (239,165040) := link 1 r1499 (by decide)
set_option maxRecDepth 8192 in
theorem r1511 : state 1511 = (239,165040) := link 11 r1500 (by decide)
set_option maxRecDepth 8192 in
theorem r1512 : state 1512 = (240,166551) := link 1 r1511 (by decide)
set_option maxRecDepth 8192 in
theorem r1523 : state 1523 = (240,166551) := link 11 r1512 (by decide)
set_option maxRecDepth 8192 in
theorem r1531 : state 1531 = (241,168074) := link 8 r1523 (by decide)
set_option maxRecDepth 8192 in
theorem r1536 : state 1536 = (242,169605) := link 5 r1531 (by decide)
set_option maxRecDepth 8192 in
theorem r1543 : state 1543 = (242,169605) := link 7 r1536 (by decide)
set_option maxRecDepth 8192 in
theorem r1549 : state 1549 = (243,171148) := link 6 r1543 (by decide)
set_option maxRecDepth 8192 in
theorem r1553 : state 1553 = (244,172697) := link 4 r1549 (by decide)
set_option maxRecDepth 8192 in
theorem r1559 : state 1559 = (245,174250) := link 6 r1553 (by decide)
set_option maxRecDepth 8192 in
theorem r1567 : state 1567 = (246,175809) := link 8 r1559 (by decide)
set_option maxRecDepth 8192 in
theorem r1571 : state 1571 = (247,177376) := link 4 r1567 (by decide)
set_option maxRecDepth 8192 in
theorem r1579 : state 1579 = (248,178947) := link 8 r1571 (by decide)
set_option maxRecDepth 8192 in
theorem r1583 : state 1583 = (249,180526) := link 4 r1579 (by decide)
set_option maxRecDepth 8192 in
theorem r1597 : state 1597 = (250,182109) := link 14 r1583 (by decide)
set_option maxRecDepth 8192 in
theorem r1598 : state 1598 = (251,183706) := link 1 r1597 (by decide)
set_option maxRecDepth 8192 in
theorem r1601 : state 1601 = (251,183706) := link 3 r1598 (by decide)
set_option maxRecDepth 8192 in
theorem r1602 : state 1602 = (252,185307) := link 1 r1601 (by decide)
set_option maxRecDepth 8192 in
theorem r1607 : state 1607 = (252,185307) := link 5 r1602 (by decide)
set_option maxRecDepth 8192 in
theorem r1609 : state 1609 = (253,186914) := link 2 r1607 (by decide)
set_option maxRecDepth 8192 in
theorem r1613 : state 1613 = (254,188523) := link 4 r1609 (by decide)
set_option maxRecDepth 8192 in
theorem r1619 : state 1619 = (255,190136) := link 6 r1613 (by decide)
set_option maxRecDepth 8192 in
theorem r1621 : state 1621 = (256,191755) := link 2 r1619 (by decide)
set_option maxRecDepth 8192 in
theorem r1627 : state 1627 = (257,193376) := link 6 r1621 (by decide)
set_option maxRecDepth 8192 in
theorem r1628 : state 1628 = (258,195003) := link 1 r1627 (by decide)
set_option maxRecDepth 8192 in
theorem r1632 : state 1632 = (258,195003) := link 4 r1628 (by decide)
set_option maxRecDepth 8192 in
theorem r1637 : state 1637 = (258,195003) := link 5 r1632 (by decide)
set_option maxRecDepth 8192 in
theorem r1638 : state 1638 = (259,196640) := link 1 r1637 (by decide)
set_option maxRecDepth 8192 in
theorem r1657 : state 1657 = (259,196640) := link 19 r1638 (by decide)
set_option maxRecDepth 8192 in
theorem r1658 : state 1658 = (260,198297) := link 1 r1657 (by decide)
set_option maxRecDepth 8192 in
theorem r1663 : state 1663 = (260,198297) := link 5 r1658 (by decide)
set_option maxRecDepth 8192 in
theorem r1667 : state 1667 = (261,199960) := link 4 r1663 (by decide)
set_option maxRecDepth 8192 in
theorem r1668 : state 1668 = (262,201627) := link 1 r1667 (by decide)
set_option maxRecDepth 8192 in
theorem r1669 : state 1669 = (262,201627) := link 1 r1668 (by decide)
set_option maxRecDepth 8192 in
theorem r1693 : state 1693 = (263,203296) := link 24 r1669 (by decide)
set_option maxRecDepth 8192 in
theorem r1694 : state 1694 = (264,204989) := link 1 r1693 (by decide)
set_option maxRecDepth 8192 in
theorem r1697 : state 1697 = (264,204989) := link 3 r1694 (by decide)
set_option maxRecDepth 8192 in
theorem r1699 : state 1699 = (265,206686) := link 2 r1697 (by decide)
set_option maxRecDepth 8192 in
theorem r1700 : state 1700 = (266,208385) := link 1 r1699 (by decide)
set_option maxRecDepth 8192 in
theorem r1709 : state 1709 = (266,208385) := link 9 r1700 (by decide)
set_option maxRecDepth 8192 in
theorem r1710 : state 1710 = (267,210094) := link 1 r1709 (by decide)
set_option maxRecDepth 8192 in
theorem r1721 : state 1721 = (267,210094) := link 11 r1710 (by decide)
set_option maxRecDepth 8192 in
theorem r1722 : state 1722 = (268,211815) := link 1 r1721 (by decide)
set_option maxRecDepth 8192 in
theorem r1723 : state 1723 = (268,211815) := link 1 r1722 (by decide)
set_option maxRecDepth 8192 in
theorem r1728 : state 1728 = (269,213538) := link 5 r1723 (by decide)
set_option maxRecDepth 8192 in
theorem r1733 : state 1733 = (269,213538) := link 5 r1728 (by decide)
set_option maxRecDepth 8192 in
theorem r1741 : state 1741 = (270,215271) := link 8 r1733 (by decide)
set_option maxRecDepth 8192 in
theorem r1742 : state 1742 = (271,217012) := link 1 r1741 (by decide)
set_option maxRecDepth 8192 in
theorem r1747 : state 1747 = (271,217012) := link 5 r1742 (by decide)
set_option maxRecDepth 8192 in
theorem r1748 : state 1748 = (272,218759) := link 1 r1747 (by decide)
set_option maxRecDepth 8192 in
theorem r1753 : state 1753 = (272,218759) := link 5 r1748 (by decide)
set_option maxRecDepth 8192 in
theorem r1754 : state 1754 = (273,220512) := link 1 r1753 (by decide)
set_option maxRecDepth 8192 in
theorem r1759 : state 1759 = (273,220512) := link 5 r1754 (by decide)
set_option maxRecDepth 8192 in
theorem r1777 : state 1777 = (274,222271) := link 18 r1759 (by decide)
set_option maxRecDepth 8192 in
theorem r1783 : state 1783 = (275,224048) := link 6 r1777 (by decide)
set_option maxRecDepth 8192 in
theorem r1787 : state 1787 = (276,225831) := link 4 r1783 (by decide)
set_option maxRecDepth 8192 in
theorem r1789 : state 1789 = (277,227618) := link 2 r1787 (by decide)
set_option maxRecDepth 8192 in
theorem r1790 : state 1790 = (278,229407) := link 1 r1789 (by decide)
set_option maxRecDepth 8192 in
theorem r1801 : state 1801 = (278,229407) := link 11 r1790 (by decide)
set_option maxRecDepth 8192 in
theorem r1811 : state 1811 = (279,231208) := link 10 r1801 (by decide)
set_option maxRecDepth 8192 in
theorem r1812 : state 1812 = (280,233019) := link 1 r1811 (by decide)
set_option maxRecDepth 8192 in
theorem r1823 : state 1823 = (280,233019) := link 11 r1812 (by decide)
set_option maxRecDepth 8192 in
theorem r1824 : state 1824 = (281,234842) := link 1 r1823 (by decide)
set_option maxRecDepth 8192 in
theorem r1831 : state 1831 = (281,234842) := link 7 r1824 (by decide)
set_option maxRecDepth 8192 in
theorem r1847 : state 1847 = (282,236673) := link 16 r1831 (by decide)
set_option maxRecDepth 8192 in
theorem r1861 : state 1861 = (283,238520) := link 14 r1847 (by decide)
set_option maxRecDepth 8192 in
theorem r1867 : state 1867 = (284,240381) := link 6 r1861 (by decide)
set_option maxRecDepth 8192 in
theorem r1871 : state 1871 = (285,242248) := link 4 r1867 (by decide)
set_option maxRecDepth 8192 in
theorem r1873 : state 1873 = (286,244119) := link 2 r1871 (by decide)
set_option maxRecDepth 8192 in
theorem r1874 : state 1874 = (287,245992) := link 1 r1873 (by decide)
set_option maxRecDepth 8192 in
theorem r1877 : state 1877 = (287,245992) := link 3 r1874 (by decide)
set_option maxRecDepth 8192 in
theorem r1879 : state 1879 = (288,247869) := link 2 r1877 (by decide)
set_option maxRecDepth 8192 in
theorem r1880 : state 1880 = (289,249748) := link 1 r1879 (by decide)
set_option maxRecDepth 8192 in
theorem r1889 : state 1889 = (289,249748) := link 9 r1880 (by decide)
set_option maxRecDepth 8192 in
theorem r1890 : state 1890 = (290,251637) := link 1 r1889 (by decide)
set_option maxRecDepth 8192 in
theorem r1901 : state 1901 = (290,251637) := link 11 r1890 (by decide)
set_option maxRecDepth 8192 in
theorem r1907 : state 1907 = (291,253538) := link 6 r1901 (by decide)
set_option maxRecDepth 8192 in
theorem r1908 : state 1908 = (292,255445) := link 1 r1907 (by decide)
set_option maxRecDepth 8192 in
theorem r1913 : state 1913 = (292,255445) := link 5 r1908 (by decide)
set_option maxRecDepth 8192 in
theorem r1914 : state 1914 = (293,257358) := link 1 r1913 (by decide)
set_option maxRecDepth 8192 in
theorem r1920 : state 1920 = (293,257358) := link 6 r1914 (by decide)
set_option maxRecDepth 8192 in
theorem r1931 : state 1931 = (293,257358) := link 11 r1920 (by decide)
set_option maxRecDepth 8192 in
theorem r1933 : state 1933 = (294,259289) := link 2 r1931 (by decide)
set_option maxRecDepth 8192 in
theorem r1934 : state 1934 = (295,261222) := link 1 r1933 (by decide)
set_option maxRecDepth 8192 in
theorem r1949 : state 1949 = (295,261222) := link 15 r1934 (by decide)
set_option maxRecDepth 8192 in
theorem r1951 : state 1951 = (296,263171) := link 2 r1949 (by decide)
set_option maxRecDepth 8192 in
theorem r1973 : state 1973 = (297,265122) := link 22 r1951 (by decide)
set_option maxRecDepth 8192 in
theorem r1979 : state 1979 = (298,267095) := link 6 r1973 (by decide)
set_option maxRecDepth 8192 in
theorem r1987 : state 1987 = (299,269074) := link 8 r1979 (by decide)
set_option maxRecDepth 8192 in
theorem r1993 : state 1993 = (300,271061) := link 6 r1987 (by decide)
set_option maxRecDepth 8192 in
theorem r1994 : state 1994 = (301,273054) := link 1 r1993 (by decide)
set_option maxRecDepth 8192 in
theorem r1997 : state 1997 = (301,273054) := link 3 r1994 (by decide)
set_option maxRecDepth 8192 in
theorem r1999 : state 1999 = (302,275051) := link 2 r1997 (by decide)
set_option maxRecDepth 8192 in
theorem r2000 : state 2000 = (303,277050) := link 1 r1999 (by decide)
set_option maxRecDepth 8192 in
theorem r2003 : state 2003 = (303,277050) := link 3 r2000 (by decide)
set_option maxRecDepth 8192 in
theorem r2011 : state 2011 = (304,279053) := link 8 r2003 (by decide)
set_option maxRecDepth 8192 in
theorem r2016 : state 2016 = (305,281064) := link 5 r2011 (by decide)
set_option maxRecDepth 8192 in
theorem r2017 : state 2017 = (305,281064) := link 1 r2016 (by decide)
set_option maxRecDepth 8192 in
theorem r2027 : state 2027 = (306,283081) := link 10 r2017 (by decide)
set_option maxRecDepth 8192 in
theorem r2028 : state 2028 = (307,285108) := link 1 r2027 (by decide)
set_option maxRecDepth 8192 in
theorem r2029 : state 2029 = (307,285108) := link 1 r2028 (by decide)
set_option maxRecDepth 8192 in
theorem r2039 : state 2039 = (308,287137) := link 10 r2029 (by decide)
set_option maxRecDepth 8192 in
theorem r2053 : state 2053 = (309,289176) := link 14 r2039 (by decide)
set_option maxRecDepth 8192 in
theorem r2054 : state 2054 = (310,291229) := link 1 r2053 (by decide)
set_option maxRecDepth 8192 in
theorem r2063 : state 2063 = (310,291229) := link 9 r2054 (by decide)
set_option maxRecDepth 8192 in
theorem r2069 : state 2069 = (311,293292) := link 6 r2063 (by decide)
set_option maxRecDepth 8192 in
theorem r2070 : state 2070 = (312,295361) := link 1 r2069 (by decide)
set_option maxRecDepth 8192 in
theorem r2081 : state 2081 = (312,295361) := link 11 r2070 (by decide)
set_option maxRecDepth 8192 in
theorem r2083 : state 2083 = (313,297442) := link 2 r2081 (by decide)
set_option maxRecDepth 8192 in
theorem r2087 : state 2087 = (314,299525) := link 4 r2083 (by decide)
set_option maxRecDepth 8192 in
theorem r2089 : state 2089 = (315,301612) := link 2 r2087 (by decide)
set_option maxRecDepth 8192 in
theorem r2090 : state 2090 = (316,303701) := link 1 r2089 (by decide)
set_option maxRecDepth 8192 in
theorem r2099 : state 2099 = (316,303701) := link 9 r2090 (by decide)
set_option maxRecDepth 8192 in
theorem r2111 : state 2111 = (317,305800) := link 12 r2099 (by decide)
set_option maxRecDepth 8192 in
theorem r2112 : state 2112 = (318,307911) := link 1 r2111 (by decide)
set_option maxRecDepth 8192 in
theorem r2113 : state 2113 = (318,307911) := link 1 r2112 (by decide)
set_option maxRecDepth 8192 in
theorem r2129 : state 2129 = (319,310024) := link 16 r2113 (by decide)
set_option maxRecDepth 8192 in
theorem r2130 : state 2130 = (320,312153) := link 1 r2129 (by decide)
set_option maxRecDepth 8192 in
theorem r2131 : state 2131 = (320,312153) := link 1 r2130 (by decide)
set_option maxRecDepth 8192 in
theorem r2137 : state 2137 = (321,314284) := link 6 r2131 (by decide)
set_option maxRecDepth 8192 in
theorem r2138 : state 2138 = (322,316421) := link 1 r2137 (by decide)
set_option maxRecDepth 8192 in
theorem r2141 : state 2141 = (322,316421) := link 3 r2138 (by decide)
set_option maxRecDepth 8192 in
theorem r2142 : state 2142 = (323,318562) := link 1 r2141 (by decide)
set_option maxRecDepth 8192 in
theorem r2143 : state 2143 = (323,318562) := link 1 r2142 (by decide)
set_option maxRecDepth 8192 in
theorem r2153 : state 2153 = (324,320705) := link 10 r2143 (by decide)
set_option maxRecDepth 8192 in
theorem r2154 : state 2154 = (325,322858) := link 1 r2153 (by decide)
set_option maxRecDepth 8192 in
theorem r2161 : state 2161 = (325,322858) := link 7 r2154 (by decide)
set_option maxRecDepth 8192 in
theorem r2179 : state 2179 = (326,325019) := link 18 r2161 (by decide)
set_option maxRecDepth 8192 in
theorem r2180 : state 2180 = (327,327198) := link 1 r2179 (by decide)
set_option maxRecDepth 8192 in
theorem r2203 : state 2203 = (327,327198) := link 23 r2180 (by decide)
set_option maxRecDepth 8192 in
theorem r2207 : state 2207 = (328,329401) := link 4 r2203 (by decide)
set_option maxRecDepth 8192 in
theorem r2208 : state 2208 = (329,331608) := link 1 r2207 (by decide)
set_option maxRecDepth 8192 in
theorem r2213 : state 2213 = (329,331608) := link 5 r2208 (by decide)
set_option maxRecDepth 8192 in
theorem r2221 : state 2221 = (330,333821) := link 8 r2213 (by decide)
set_option maxRecDepth 8192 in
theorem r2237 : state 2237 = (331,336042) := link 16 r2221 (by decide)
set_option maxRecDepth 8192 in
theorem r2239 : state 2239 = (332,338279) := link 2 r2237 (by decide)
set_option maxRecDepth 8192 in
theorem r2243 : state 2243 = (333,340518) := link 4 r2239 (by decide)
set_option maxRecDepth 8192 in
theorem r2251 : state 2251 = (334,342761) := link 8 r2243 (by decide)
set_option maxRecDepth 8192 in
theorem r2267 : state 2267 = (335,345012) := link 16 r2251 (by decide)
set_option maxRecDepth 8192 in
theorem r2268 : state 2268 = (336,347279) := link 1 r2267 (by decide)
set_option maxRecDepth 8192 in
theorem r2269 : state 2269 = (336,347279) := link 1 r2268 (by decide)
set_option maxRecDepth 8192 in
theorem r2273 : state 2273 = (337,349548) := link 4 r2269 (by decide)
set_option maxRecDepth 8192 in
theorem r2281 : state 2281 = (338,351821) := link 8 r2273 (by decide)
set_option maxRecDepth 8192 in
theorem r2287 : state 2287 = (339,354102) := link 6 r2281 (by decide)
set_option maxRecDepth 8192 in
theorem r2293 : state 2293 = (340,356389) := link 6 r2287 (by decide)
set_option maxRecDepth 8192 in
theorem r2297 : state 2297 = (341,358682) := link 4 r2293 (by decide)
set_option maxRecDepth 8192 in
theorem r2304 : state 2304 = (342,360979) := link 7 r2297 (by decide)
set_option maxRecDepth 8192 in
theorem r2309 : state 2309 = (342,360979) := link 5 r2304 (by decide)
set_option maxRecDepth 8192 in
theorem r2311 : state 2311 = (343,363288) := link 2 r2309 (by decide)
set_option maxRecDepth 8192 in
theorem r2333 : state 2333 = (344,365599) := link 22 r2311 (by decide)
set_option maxRecDepth 8192 in
theorem r2339 : state 2339 = (345,367932) := link 6 r2333 (by decide)
set_option maxRecDepth 8192 in
theorem r2340 : state 2340 = (346,370271) := link 1 r2339 (by decide)
set_option maxRecDepth 8192 in
theorem r2341 : state 2341 = (346,370271) := link 1 r2340 (by decide)
set_option maxRecDepth 8192 in
theorem r2347 : state 2347 = (347,372612) := link 6 r2341 (by decide)
set_option maxRecDepth 8192 in
theorem r2351 : state 2351 = (348,374959) := link 4 r2347 (by decide)
set_option maxRecDepth 8192 in
theorem r2357 : state 2357 = (349,377310) := link 6 r2351 (by decide)
set_option maxRecDepth 8192 in
theorem r2371 : state 2371 = (350,379667) := link 14 r2357 (by decide)
set_option maxRecDepth 8192 in
theorem r2377 : state 2377 = (351,382038) := link 6 r2371 (by decide)
set_option maxRecDepth 8192 in
theorem r2381 : state 2381 = (352,384415) := link 4 r2377 (by decide)
set_option maxRecDepth 8192 in
theorem r2383 : state 2383 = (353,386796) := link 2 r2381 (by decide)
set_option maxRecDepth 8192 in
theorem r2384 : state 2384 = (354,389179) := link 1 r2383 (by decide)
set_option maxRecDepth 8192 in
theorem r2389 : state 2389 = (354,389179) := link 5 r2384 (by decide)
set_option maxRecDepth 8192 in
theorem r2393 : state 2393 = (355,391568) := link 4 r2389 (by decide)
set_option maxRecDepth 8192 in
theorem r2399 : state 2399 = (356,393961) := link 6 r2393 (by decide)
set_option maxRecDepth 8192 in
theorem r2400 : state 2400 = (357,396360) := link 1 r2399 (by decide)
set_option maxRecDepth 8192 in
theorem r2411 : state 2411 = (357,396360) := link 11 r2400 (by decide)
set_option maxRecDepth 8192 in
theorem r2417 : state 2417 = (358,398771) := link 6 r2411 (by decide)
set_option maxRecDepth 8192 in
theorem r2423 : state 2423 = (359,401188) := link 6 r2417 (by decide)
set_option maxRecDepth 8192 in
theorem r2437 : state 2437 = (360,403611) := link 14 r2423 (by decide)
set_option maxRecDepth 8192 in
theorem r2441 : state 2441 = (361,406048) := link 4 r2437 (by decide)
set_option maxRecDepth 8192 in
theorem r2447 : state 2447 = (362,408489) := link 6 r2441 (by decide)
set_option maxRecDepth 8192 in
theorem r2459 : state 2459 = (363,410936) := link 12 r2447 (by decide)
set_option maxRecDepth 8192 in
theorem r2467 : state 2467 = (364,413395) := link 8 r2459 (by decide)
set_option maxRecDepth 8192 in
theorem r2473 : state 2473 = (365,415862) := link 6 r2467 (by decide)
set_option maxRecDepth 8192 in
theorem r2477 : state 2477 = (366,418335) := link 4 r2473 (by decide)
set_option maxRecDepth 8192 in
theorem r2496 : state 2496 = (367,420812) := link 19 r2477 (by decide)
set_option maxRecDepth 8192 in
theorem r2503 : state 2503 = (367,420812) := link 7 r2496 (by decide)
set_option maxRecDepth 8192 in
theorem r2521 : state 2521 = (368,423315) := link 18 r2503 (by decide)
set_option maxRecDepth 8192 in
theorem r2531 : state 2531 = (369,425836) := link 10 r2521 (by decide)
set_option maxRecDepth 8192 in
theorem r2539 : state 2539 = (370,428367) := link 8 r2531 (by decide)
set_option maxRecDepth 8192 in
theorem r2543 : state 2543 = (371,430906) := link 4 r2539 (by decide)
set_option maxRecDepth 8192 in
theorem r2544 : state 2544 = (372,433449) := link 1 r2543 (by decide)
set_option maxRecDepth 8192 in
theorem r2549 : state 2549 = (372,433449) := link 5 r2544 (by decide)
set_option maxRecDepth 8192 in
theorem r2550 : state 2550 = (373,435998) := link 1 r2549 (by decide)
set_option maxRecDepth 8192 in
theorem r2551 : state 2551 = (373,435998) := link 1 r2550 (by decide)
set_option maxRecDepth 8192 in
theorem r2557 : state 2557 = (374,438549) := link 6 r2551 (by decide)
set_option maxRecDepth 8192 in
theorem r2579 : state 2579 = (375,441106) := link 22 r2557 (by decide)
set_option maxRecDepth 8192 in
theorem r2580 : state 2580 = (376,443685) := link 1 r2579 (by decide)
set_option maxRecDepth 8192 in
theorem r2591 : state 2591 = (376,443685) := link 11 r2580 (by decide)
set_option maxRecDepth 8192 in
theorem r2592 : state 2592 = (377,446276) := link 1 r2591 (by decide)
set_option maxRecDepth 8192 in
theorem r2593 : state 2593 = (377,446276) := link 1 r2592 (by decide)
set_option maxRecDepth 8192 in
theorem r2609 : state 2609 = (378,448869) := link 16 r2593 (by decide)
set_option maxRecDepth 8192 in
theorem r2617 : state 2617 = (379,451478) := link 8 r2609 (by decide)
set_option maxRecDepth 8192 in
theorem r2621 : state 2621 = (380,454095) := link 4 r2617 (by decide)
set_option maxRecDepth 8192 in
theorem r2633 : state 2633 = (381,456716) := link 12 r2621 (by decide)
set_option maxRecDepth 8192 in
theorem r2647 : state 2647 = (382,459349) := link 14 r2633 (by decide)
set_option maxRecDepth 8192 in
theorem r2657 : state 2657 = (383,461996) := link 10 r2647 (by decide)
set_option maxRecDepth 8192 in
theorem r2658 : state 2658 = (384,464653) := link 1 r2657 (by decide)
set_option maxRecDepth 8192 in
theorem r2659 : state 2659 = (384,464653) := link 1 r2658 (by decide)
set_option maxRecDepth 8192 in
theorem r2663 : state 2663 = (385,467312) := link 4 r2659 (by decide)
set_option maxRecDepth 8192 in
theorem r2664 : state 2664 = (386,469975) := link 1 r2663 (by decide)
set_option maxRecDepth 8192 in
theorem r2671 : state 2671 = (386,469975) := link 7 r2664 (by decide)
set_option maxRecDepth 8192 in
theorem r2677 : state 2677 = (387,472646) := link 6 r2671 (by decide)
set_option maxRecDepth 8192 in
theorem r2683 : state 2683 = (388,475323) := link 6 r2677 (by decide)
set_option maxRecDepth 8192 in
theorem r2684 : state 2684 = (389,478006) := link 1 r2683 (by decide)
set_option maxRecDepth 8192 in
theorem r2687 : state 2687 = (389,478006) := link 3 r2684 (by decide)
set_option maxRecDepth 8192 in
theorem r2688 : state 2688 = (390,480693) := link 1 r2687 (by decide)
set_option maxRecDepth 8192 in
theorem r2689 : state 2689 = (390,480693) := link 1 r2688 (by decide)
set_option maxRecDepth 8192 in
theorem r2693 : state 2693 = (391,483382) := link 4 r2689 (by decide)
set_option maxRecDepth 8192 in
theorem r2699 : state 2699 = (392,486075) := link 6 r2693 (by decide)
set_option maxRecDepth 8192 in
theorem r2707 : state 2707 = (393,488774) := link 8 r2699 (by decide)
set_option maxRecDepth 8192 in
theorem r2711 : state 2711 = (394,491481) := link 4 r2707 (by decide)
set_option maxRecDepth 8192 in
theorem r2713 : state 2713 = (395,494192) := link 2 r2711 (by decide)
set_option maxRecDepth 8192 in
theorem r2719 : state 2719 = (396,496905) := link 6 r2713 (by decide)
set_option maxRecDepth 8192 in
theorem r2729 : state 2729 = (397,499624) := link 10 r2719 (by decide)
set_option maxRecDepth 8192 in
theorem r2731 : state 2731 = (398,502353) := link 2 r2729 (by decide)
set_option maxRecDepth 8192 in
theorem r2741 : state 2741 = (399,505084) := link 10 r2731 (by decide)
set_option maxRecDepth 8192 in
theorem r2749 : state 2749 = (400,507825) := link 8 r2741 (by decide)
set_option maxRecDepth 8192 in
theorem r2753 : state 2753 = (401,510574) := link 4 r2749 (by decide)
set_option maxRecDepth 8192 in
theorem r2754 : state 2754 = (402,513327) := link 1 r2753 (by decide)
set_option maxRecDepth 8192 in
theorem r2767 : state 2767 = (402,513327) := link 13 r2754 (by decide)
set_option maxRecDepth 8192 in
theorem r2768 : state 2768 = (403,516094) := link 1 r2767 (by decide)
set_option maxRecDepth 8192 in
theorem r2777 : state 2777 = (403,516094) := link 9 r2768 (by decide)
set_option maxRecDepth 8192 in
theorem r2784 : state 2784 = (404,518871) := link 7 r2777 (by decide)
set_option maxRecDepth 8192 in
theorem r2789 : state 2789 = (404,518871) := link 5 r2784 (by decide)
set_option maxRecDepth 8192 in
theorem r2791 : state 2791 = (405,521660) := link 2 r2789 (by decide)
set_option maxRecDepth 8192 in
theorem r2797 : state 2797 = (406,524451) := link 6 r2791 (by decide)
set_option maxRecDepth 8192 in
theorem r2798 : state 2798 = (407,527248) := link 1 r2797 (by decide)
set_option maxRecDepth 8192 in
theorem r2801 : state 2801 = (407,527248) := link 3 r2798 (by decide)
set_option maxRecDepth 8192 in
theorem r2803 : state 2803 = (408,530049) := link 2 r2801 (by decide)
set_option maxRecDepth 8192 in
theorem r2819 : state 2819 = (409,532852) := link 16 r2803 (by decide)
set_option maxRecDepth 8192 in
theorem r2820 : state 2820 = (410,535671) := link 1 r2819 (by decide)
set_option maxRecDepth 8192 in
theorem r2833 : state 2833 = (410,535671) := link 13 r2820 (by decide)
set_option maxRecDepth 8192 in
theorem r2837 : state 2837 = (411,538504) := link 4 r2833 (by decide)
set_option maxRecDepth 8192 in
theorem r2843 : state 2843 = (412,541341) := link 6 r2837 (by decide)
set_option maxRecDepth 8192 in
theorem r2851 : state 2851 = (413,544184) := link 8 r2843 (by decide)
set_option maxRecDepth 8192 in
theorem r2857 : state 2857 = (414,547035) := link 6 r2851 (by decide)
set_option maxRecDepth 8192 in
theorem r2861 : state 2861 = (415,549892) := link 4 r2857 (by decide)
set_option maxRecDepth 8192 in
theorem r2879 : state 2879 = (416,552753) := link 18 r2861 (by decide)
set_option maxRecDepth 8192 in
theorem r2880 : state 2880 = (417,555632) := link 1 r2879 (by decide)
set_option maxRecDepth 8192 in
theorem r2887 : state 2887 = (417,555632) := link 7 r2880 (by decide)
set_option maxRecDepth 8192 in
theorem r2897 : state 2897 = (418,558519) := link 10 r2887 (by decide)
set_option maxRecDepth 8192 in
theorem r2903 : state 2903 = (419,561416) := link 6 r2897 (by decide)
set_option maxRecDepth 8192 in
theorem r2909 : state 2909 = (420,564319) := link 6 r2903 (by decide)
set_option maxRecDepth 8192 in
theorem r2917 : state 2917 = (421,567228) := link 8 r2909 (by decide)
set_option maxRecDepth 8192 in
theorem r2918 : state 2918 = (422,570145) := link 1 r2917 (by decide)
set_option maxRecDepth 8192 in
theorem r2927 : state 2927 = (422,570145) := link 9 r2918 (by decide)
set_option maxRecDepth 8192 in
theorem r2939 : state 2939 = (423,573072) := link 12 r2927 (by decide)
set_option maxRecDepth 8192 in
theorem r2940 : state 2940 = (424,576011) := link 1 r2939 (by decide)
set_option maxRecDepth 8192 in
theorem r2953 : state 2953 = (424,576011) := link 13 r2940 (by decide)
set_option maxRecDepth 8192 in
theorem r2957 : state 2957 = (425,578964) := link 4 r2953 (by decide)
set_option maxRecDepth 8192 in
theorem r2963 : state 2963 = (426,581921) := link 6 r2957 (by decide)
set_option maxRecDepth 8192 in
theorem r2969 : state 2969 = (427,584884) := link 6 r2963 (by decide)
set_option maxRecDepth 8192 in
theorem r2971 : state 2971 = (428,587853) := link 2 r2969 (by decide)
set_option maxRecDepth 8192 in
theorem r2976 : state 2976 = (429,590824) := link 5 r2971 (by decide)
set_option maxRecDepth 8192 in
theorem r2999 : state 2999 = (429,590824) := link 23 r2976 (by decide)
set_option maxRecDepth 8192 in
theorem r3000 : state 3000 = (430,593823) := link 1 r2999 (by decide)
set_option maxRecDepth 8192 in
theorem r3001 : state 3001 = (430,593823) := link 1 r3000 (by decide)
set_option maxRecDepth 8192 in
theorem r3002 : state 3002 = (431,596824) := link 1 r3001 (by decide)
set_option maxRecDepth 8192 in
theorem r3011 : state 3011 = (431,596824) := link 9 r3002 (by decide)
set_option maxRecDepth 8192 in
theorem r3019 : state 3019 = (432,599835) := link 8 r3011 (by decide)
set_option maxRecDepth 8192 in
theorem r3023 : state 3023 = (433,602854) := link 4 r3019 (by decide)
set_option maxRecDepth 8192 in
theorem r3037 : state 3037 = (434,605877) := link 14 r3023 (by decide)
set_option maxRecDepth 8192 in
theorem r3041 : state 3041 = (435,608914) := link 4 r3037 (by decide)
set_option maxRecDepth 8192 in
theorem r3049 : state 3049 = (436,611955) := link 8 r3041 (by decide)
set_option maxRecDepth 8192 in
theorem r3061 : state 3061 = (437,615004) := link 12 r3049 (by decide)
set_option maxRecDepth 8192 in
theorem r3067 : state 3067 = (438,618065) := link 6 r3061 (by decide)
set_option maxRecDepth 8192 in
theorem r3072 : state 3072 = (439,621132) := link 5 r3067 (by decide)
set_option maxRecDepth 8192 in
theorem r3079 : state 3079 = (439,621132) := link 7 r3072 (by decide)
set_option maxRecDepth 8192 in
theorem r3083 : state 3083 = (440,624211) := link 4 r3079 (by decide)
set_option maxRecDepth 8192 in
theorem r3089 : state 3089 = (441,627294) := link 6 r3083 (by decide)
set_option maxRecDepth 8192 in
theorem r3109 : state 3109 = (442,630383) := link 20 r3089 (by decide)
set_option maxRecDepth 8192 in
theorem r3119 : state 3119 = (443,633492) := link 10 r3109 (by decide)
set_option maxRecDepth 8192 in
theorem r3121 : state 3121 = (444,636611) := link 2 r3119 (by decide)
set_option maxRecDepth 8192 in
theorem r3122 : state 3122 = (445,639732) := link 1 r3121 (by decide)
set_option maxRecDepth 8192 in
theorem r3137 : state 3137 = (445,639732) := link 15 r3122 (by decide)
set_option maxRecDepth 8192 in
theorem r3163 : state 3163 = (446,642869) := link 26 r3137 (by decide)
set_option maxRecDepth 8192 in
theorem r3167 : state 3167 = (447,646032) := link 4 r3163 (by decide)
set_option maxRecDepth 8192 in
theorem r3168 : state 3168 = (448,649199) := link 1 r3167 (by decide)
set_option maxRecDepth 8192 in
theorem r3169 : state 3169 = (448,649199) := link 1 r3168 (by decide)
set_option maxRecDepth 8192 in
theorem r3181 : state 3181 = (449,652368) := link 12 r3169 (by decide)
set_option maxRecDepth 8192 in
theorem r3187 : state 3187 = (450,655549) := link 6 r3181 (by decide)
set_option maxRecDepth 8192 in
theorem r3188 : state 3188 = (451,658736) := link 1 r3187 (by decide)
set_option maxRecDepth 8192 in
theorem r3191 : state 3191 = (451,658736) := link 3 r3188 (by decide)
set_option maxRecDepth 8192 in
theorem r3203 : state 3203 = (452,661927) := link 12 r3191 (by decide)
set_option maxRecDepth 8192 in
theorem r3209 : state 3209 = (453,665130) := link 6 r3203 (by decide)
set_option maxRecDepth 8192 in
theorem r3210 : state 3210 = (454,668339) := link 1 r3209 (by decide)
set_option maxRecDepth 8192 in
theorem r3217 : state 3217 = (454,668339) := link 7 r3210 (by decide)
set_option maxRecDepth 8192 in
theorem r3218 : state 3218 = (455,671556) := link 1 r3217 (by decide)
set_option maxRecDepth 8192 in
theorem r3221 : state 3221 = (455,671556) := link 3 r3218 (by decide)
set_option maxRecDepth 8192 in
theorem r3229 : state 3229 = (456,674777) := link 8 r3221 (by decide)
set_option maxRecDepth 8192 in
theorem r3251 : state 3251 = (457,678006) := link 22 r3229 (by decide)
set_option maxRecDepth 8192 in
theorem r3253 : state 3253 = (458,681257) := link 2 r3251 (by decide)
set_option maxRecDepth 8192 in
theorem r3257 : state 3257 = (459,684510) := link 4 r3253 (by decide)
set_option maxRecDepth 8192 in
theorem r3259 : state 3259 = (460,687767) := link 2 r3257 (by decide)
set_option maxRecDepth 8192 in
theorem r3264 : state 3264 = (461,691026) := link 5 r3259 (by decide)
set_option maxRecDepth 8192 in
theorem r3271 : state 3271 = (461,691026) := link 7 r3264 (by decide)
set_option maxRecDepth 8192 in
theorem r3299 : state 3299 = (462,694297) := link 28 r3271 (by decide)
set_option maxRecDepth 8192 in
theorem r3300 : state 3300 = (463,697596) := link 1 r3299 (by decide)
set_option maxRecDepth 8192 in
theorem r3301 : state 3301 = (463,697596) := link 1 r3300 (by decide)
set_option maxRecDepth 8192 in
theorem r3307 : state 3307 = (464,700897) := link 6 r3301 (by decide)
set_option maxRecDepth 8192 in
theorem r3313 : state 3313 = (465,704204) := link 6 r3307 (by decide)
set_option maxRecDepth 8192 in
theorem r3314 : state 3314 = (466,707517) := link 1 r3313 (by decide)
set_option maxRecDepth 8192 in
theorem r3319 : state 3319 = (466,707517) := link 5 r3314 (by decide)
set_option maxRecDepth 8192 in
theorem r3323 : state 3323 = (467,710836) := link 4 r3319 (by decide)
set_option maxRecDepth 8192 in
theorem r3329 : state 3329 = (468,714159) := link 6 r3323 (by decide)
set_option maxRecDepth 8192 in
theorem r3331 : state 3331 = (469,717488) := link 2 r3329 (by decide)
set_option maxRecDepth 8192 in
theorem r3343 : state 3343 = (470,720819) := link 12 r3331 (by decide)
set_option maxRecDepth 8192 in
theorem r3347 : state 3347 = (471,724162) := link 4 r3343 (by decide)
set_option maxRecDepth 8192 in
theorem r3348 : state 3348 = (472,727509) := link 1 r3347 (by decide)
set_option maxRecDepth 8192 in
theorem r3359 : state 3359 = (472,727509) := link 11 r3348 (by decide)
set_option maxRecDepth 8192 in
theorem r3360 : state 3360 = (473,730868) := link 1 r3359 (by decide)
set_option maxRecDepth 8192 in
theorem r3361 : state 3361 = (473,730868) := link 1 r3360 (by decide)
set_option maxRecDepth 8192 in
theorem r3362 : state 3362 = (474,734229) := link 1 r3361 (by decide)
set_option maxRecDepth 8192 in
theorem r3371 : state 3371 = (474,734229) := link 9 r3362 (by decide)
set_option maxRecDepth 8192 in
theorem r3373 : state 3373 = (475,737600) := link 2 r3371 (by decide)
set_option maxRecDepth 8192 in
theorem r3389 : state 3389 = (476,740973) := link 16 r3373 (by decide)
set_option maxRecDepth 8192 in
theorem r3391 : state 3391 = (477,744362) := link 2 r3389 (by decide)
set_option maxRecDepth 8192 in
theorem r3407 : state 3407 = (478,747753) := link 16 r3391 (by decide)
set_option maxRecDepth 8192 in
theorem r3413 : state 3413 = (479,751160) := link 6 r3407 (by decide)
set_option maxRecDepth 8192 in
theorem r3433 : state 3433 = (480,754573) := link 20 r3413 (by decide)
set_option maxRecDepth 8192 in
theorem r3449 : state 3449 = (481,758006) := link 16 r3433 (by decide)
set_option maxRecDepth 8192 in
theorem r3450 : state 3450 = (482,761455) := link 1 r3449 (by decide)
set_option maxRecDepth 8192 in
theorem r3456 : state 3456 = (482,761455) := link 6 r3450 (by decide)
set_option maxRecDepth 8192 in
theorem r3457 : state 3457 = (482,761455) := link 1 r3456 (by decide)
set_option maxRecDepth 8192 in
theorem r3461 : state 3461 = (483,764912) := link 4 r3457 (by decide)
set_option maxRecDepth 8192 in
theorem r3463 : state 3463 = (484,768373) := link 2 r3461 (by decide)
set_option maxRecDepth 8192 in
theorem r3467 : state 3467 = (485,771836) := link 4 r3463 (by decide)
set_option maxRecDepth 8192 in
theorem r3469 : state 3469 = (486,775303) := link 2 r3467 (by decide)
set_option maxRecDepth 8192 in
theorem r3491 : state 3491 = (487,778772) := link 22 r3469 (by decide)
set_option maxRecDepth 8192 in
theorem r3499 : state 3499 = (488,782263) := link 8 r3491 (by decide)
set_option maxRecDepth 8192 in
theorem r3511 : state 3511 = (489,785762) := link 12 r3499 (by decide)
set_option maxRecDepth 8192 in
theorem r3517 : state 3517 = (490,789273) := link 6 r3511 (by decide)
set_option maxRecDepth 8192 in
theorem r3527 : state 3527 = (491,792790) := link 10 r3517 (by decide)
set_option maxRecDepth 8192 in
theorem r3529 : state 3529 = (492,796317) := link 2 r3527 (by decide)
set_option maxRecDepth 8192 in
theorem r3533 : state 3533 = (493,799846) := link 4 r3529 (by decide)
set_option maxRecDepth 8192 in
theorem r3539 : state 3539 = (494,803379) := link 6 r3533 (by decide)
set_option maxRecDepth 8192 in
theorem r3541 : state 3541 = (495,806918) := link 2 r3539 (by decide)
set_option maxRecDepth 8192 in
theorem r3542 : state 3542 = (496,810459) := link 1 r3541 (by decide)
set_option maxRecDepth 8192 in
theorem r3547 : state 3547 = (496,810459) := link 5 r3542 (by decide)
set_option maxRecDepth 8192 in
theorem r3548 : state 3548 = (497,814006) := link 1 r3547 (by decide)
set_option maxRecDepth 8192 in
theorem r3552 : state 3552 = (497,814006) := link 4 r3548 (by decide)
set_option maxRecDepth 8192 in
theorem r3557 : state 3557 = (497,814006) := link 5 r3552 (by decide)
set_option maxRecDepth 8192 in
theorem r3559 : state 3559 = (498,817563) := link 2 r3557 (by decide)
set_option maxRecDepth 8192 in
theorem r3571 : state 3571 = (499,821122) := link 12 r3559 (by decide)
set_option maxRecDepth 8192 in
theorem r3572 : state 3572 = (500,824693) := link 1 r3571 (by decide)
set_option maxRecDepth 8192 in
theorem r3582 : state 3582 = (501,828274) := link 10 r3572 (by decide)
set_option maxRecDepth 8192 in
theorem r3614 : state 3614 = (505,842670) := link 32 r3582 (by decide)
set_option maxRecDepth 8192 in
theorem r3644 : state 3644 = (510,860821) := link 30 r3614 (by decide)
set_option maxRecDepth 8192 in
theorem r3648 : state 3648 = (510,860821) := link 4 r3644 (by decide)
set_option maxRecDepth 8192 in
theorem r3660 : state 3660 = (511,864480) := link 12 r3648 (by decide)
set_option maxRecDepth 8192 in
theorem r3710 : state 3710 = (518,890299) := link 50 r3660 (by decide)
set_option maxRecDepth 8192 in
theorem r3720 : state 3720 = (519,894018) := link 10 r3710 (by decide)
set_option maxRecDepth 8192 in
theorem r3734 : state 3734 = (521,901478) := link 14 r3720 (by decide)
set_option maxRecDepth 8192 in
theorem r3744 : state 3744 = (522,905217) := link 10 r3734 (by decide)
set_option maxRecDepth 8192 in
theorem r3798 : state 3798 = (528,927883) := link 54 r3744 (by decide)
set_option maxRecDepth 8192 in
theorem r3840 : state 3840 = (532,943163) := link 42 r3798 (by decide)
set_option maxRecDepth 8192 in
theorem r3908 : state 3908 = (540,974131) := link 68 r3840 (by decide)
set_option maxRecDepth 8192 in
theorem r3930 : state 3930 = (545,993730) := link 22 r3908 (by decide)
set_option maxRecDepth 8192 in
theorem r3936 : state 3936 = (546,997661) := link 6 r3930 (by decide)
set_option maxRecDepth 8192 in
theorem r3990 : state 3990 = (550,1013507) := link 54 r3936 (by decide)
set_option maxRecDepth 8192 in
theorem r4020 : state 4020 = (555,1033550) := link 30 r3990 (by decide)
set_option maxRecDepth 8192 in
theorem r4028 : state 4028 = (557,1041598) := link 8 r4020 (by decide)
set_option maxRecDepth 8192 in
theorem r4032 : state 4032 = (557,1041598) := link 4 r4028 (by decide)
set_option maxRecDepth 8192 in
theorem r4052 : state 4052 = (559,1049698) := link 20 r4032 (by decide)
set_option maxRecDepth 8192 in
theorem r4094 : state 4094 = (564,1070091) := link 42 r4052 (by decide)
set_option maxRecDepth 8192 in
theorem r4128 : state 4128 = (567,1082428) := link 34 r4094 (by decide)
set_option maxRecDepth 8192 in
theorem r4202 : state 4202 = (575,1115676) := link 74 r4128 (by decide)
set_option maxRecDepth 8192 in
theorem r4224 : state 4224 = (578,1128323) := link 22 r4202 (by decide)
set_option maxRecDepth 8192 in
theorem r4298 : state 4298 = (590,1179453) := link 74 r4224 (by decide)
set_option maxRecDepth 8192 in
theorem r4320 : state 4320 = (590,1179453) := link 22 r4298 (by decide)
set_option maxRecDepth 8192 in
theorem r4350 : state 4350 = (594,1196805) := link 30 r4320 (by decide)
set_option maxRecDepth 8192 in
theorem r4416 : state 4416 = (600,1223095) := link 66 r4350 (by decide)
set_option maxRecDepth 8192 in
theorem r4508 : state 4508 = (611,1272162) := link 92 r4416 (by decide)
set_option maxRecDepth 8192 in
theorem r4512 : state 4512 = (611,1272162) := link 4 r4508 (by decide)
set_option maxRecDepth 8192 in
theorem r4520 : state 4520 = (614,1285711) := link 8 r4512 (by decide)
set_option maxRecDepth 8192 in
theorem r4608 : state 4608 = (623,1326832) := link 88 r4520 (by decide)
set_option maxRecDepth 8192 in
theorem r4664 : state 4664 = (631,1363992) := link 56 r4608 (by decide)
set_option maxRecDepth 8192 in
theorem r4704 : state 4704 = (635,1382738) := link 40 r4664 (by decide)
set_option maxRecDepth 8192 in
theorem r4722 : state 4722 = (636,1387459) := link 18 r4704 (by decide)
set_option maxRecDepth 8192 in
theorem r4800 : state 4800 = (646,1435105) := link 78 r4722 (by decide)
set_option maxRecDepth 8192 in
theorem r4814 : state 4814 = (648,1444719) := link 14 r4800 (by decide)
set_option maxRecDepth 8192 in
theorem r4862 : state 4862 = (651,1459228) := link 48 r4814 (by decide)
set_option maxRecDepth 8192 in
theorem r4896 : state 4896 = (654,1473865) := link 34 r4862 (by decide)
set_option maxRecDepth 8192 in
theorem r4904 : state 4904 = (655,1478768) := link 8 r4896 (by decide)
set_option maxRecDepth 8192 in
theorem r4952 : state 4952 = (662,1513291) := link 48 r4904 (by decide)
set_option maxRecDepth 8192 in
theorem r4958 : state 4958 = (663,1518248) := link 6 r4952 (by decide)
set_option maxRecDepth 8192 in
theorem r4988 : state 4988 = (667,1538144) := link 30 r4958 (by decide)
set_option maxRecDepth 8192 in
theorem r4992 : state 4992 = (667,1538144) := link 4 r4988 (by decide)
set_option maxRecDepth 8192 in
theorem r5022 : state 5022 = (673,1568180) := link 30 r4992 (by decide)
set_option maxRecDepth 8192 in
theorem r5088 : state 5088 = (680,1603597) := link 66 r5022 (by decide)
set_option maxRecDepth 8192 in
theorem r5184 : state 5184 = (690,1654953) := link 96 r5088 (by decide)
set_option maxRecDepth 8192 in
theorem r5190 : state 5190 = (691,1660142) := link 6 r5184 (by decide)
set_option maxRecDepth 8192 in
theorem r5232 : state 5232 = (695,1681006) := link 42 r5190 (by decide)
set_option maxRecDepth 8192 in
theorem r5280 : state 5280 = (700,1707289) := link 48 r5232 (by decide)
set_option maxRecDepth 8192 in
theorem r5348 : state 5348 = (707,1744482) := link 68 r5280 (by decide)
set_option maxRecDepth 8192 in
theorem r5376 : state 5376 = (708,1749833) := link 28 r5348 (by decide)
set_option maxRecDepth 8192 in
theorem r5408 : state 5408 = (713,1776800) := link 32 r5376 (by decide)
set_option maxRecDepth 8192 in
theorem r5438 : state 5438 = (718,1803917) := link 30 r5408 (by decide)
set_option maxRecDepth 8192 in
theorem r5472 : state 5472 = (722,1825721) := link 34 r5438 (by decide)
set_option maxRecDepth 8192 in
theorem r5568 : state 5568 = (734,1891889) := link 96 r5472 (by decide)
set_option maxRecDepth 8192 in
theorem r5652 : state 5652 = (743,1942404) := link 84 r5568 (by decide)
set_option maxRecDepth 8192 in
theorem r5664 : state 5664 = (746,1959373) := link 12 r5652 (by decide)
set_option maxRecDepth 8192 in
theorem r5738 : state 5738 = (754,2004973) := link 74 r5664 (by decide)
set_option maxRecDepth 8192 in
theorem r5744 : state 5744 = (756,2016457) := link 6 r5738 (by decide)
set_option maxRecDepth 8192 in
theorem r5760 : state 5760 = (757,2022206) := link 16 r5744 (by decide)
set_option maxRecDepth 8192 in
theorem r5802 : state 5802 = (761,2045360) := link 42 r5760 (by decide)
set_option maxRecDepth 8192 in
theorem r5856 : state 5856 = (769,2092010) := link 54 r5802 (by decide)
set_option maxRecDepth 8192 in
theorem r5882 : state 5882 = (775,2127224) := link 26 r5856 (by decide)
set_option maxRecDepth 8192 in
theorem r5952 : state 5952 = (780,2156813) := link 70 r5882 (by decide)
set_option maxRecDepth 8192 in
theorem r5982 : state 5982 = (782,2168747) := link 30 r5952 (by decide)
set_option maxRecDepth 8192 in
theorem r6048 : state 6048 = (789,2210908) := link 66 r5982 (by decide)
set_option maxRecDepth 8192 in
theorem r6068 : state 6068 = (791,2223028) := link 20 r6048 (by decide)
set_option maxRecDepth 8192 in
theorem r6092 : state 6092 = (795,2247360) := link 24 r6068 (by decide)
set_option maxRecDepth 8192 in
theorem r6144 : state 6144 = (801,2284102) := link 52 r6092 (by decide)
set_option maxRecDepth 8192 in
theorem r6198 : state 6198 = (805,2308786) := link 54 r6144 (by decide)
set_option maxRecDepth 8192 in
theorem r6218 : state 6218 = (809,2333616) := link 20 r6198 (by decide)
set_option maxRecDepth 8192 in
theorem r6240 : state 6240 = (811,2346066) := link 22 r6218 (by decide)
set_option maxRecDepth 8192 in
theorem r6258 : state 6258 = (813,2358570) := link 18 r6240 (by decide)
set_option maxRecDepth 8192 in
theorem r6318 : state 6318 = (822,2415165) := link 60 r6258 (by decide)
set_option maxRecDepth 8192 in
theorem r6336 : state 6336 = (824,2427817) := link 18 r6318 (by decide)
set_option maxRecDepth 8192 in
theorem r6380 : state 6380 = (832,2478689) := link 44 r6336 (by decide)
set_option maxRecDepth 8192 in
theorem r6432 : state 6432 = (836,2504323) := link 52 r6380 (by decide)
set_option maxRecDepth 8192 in
theorem r6522 : state 6522 = (843,2549658) := link 90 r6432 (by decide)
set_option maxRecDepth 8192 in
theorem r6528 : state 6528 = (843,2549658) := link 6 r6522 (by decide)
set_option maxRecDepth 8192 in
theorem r6552 : state 6552 = (846,2569285) := link 24 r6528 (by decide)
set_option maxRecDepth 8192 in
theorem r6600 : state 6600 = (853,2615298) := link 48 r6552 (by decide)
set_option maxRecDepth 8192 in
theorem r6624 : state 6624 = (855,2628524) := link 24 r6600 (by decide)
set_option maxRecDepth 8192 in
theorem r6680 : state 6680 = (861,2668486) := link 56 r6624 (by decide)
set_option maxRecDepth 8192 in
theorem r6692 : state 6692 = (863,2681866) := link 12 r6680 (by decide)
set_option maxRecDepth 8192 in
theorem r6720 : state 6720 = (867,2708698) := link 28 r6692 (by decide)
set_option maxRecDepth 8192 in
theorem r6816 : state 6816 = (876,2769639) := link 96 r6720 (by decide)
set_option maxRecDepth 8192 in
theorem r6842 : state 6842 = (881,2803792) := link 26 r6816 (by decide)
set_option maxRecDepth 8192 in
theorem r6884 : state 6884 = (886,2838135) := link 42 r6842 (by decide)
set_option maxRecDepth 8192 in
theorem r6912 : state 6912 = (889,2858852) := link 28 r6884 (by decide)
set_option maxRecDepth 8192 in
theorem r6984 : state 6984 = (898,2921483) := link 72 r6912 (by decide)
set_option maxRecDepth 8192 in
theorem r7008 : state 7008 = (901,2942472) := link 24 r6984 (by decide)
set_option maxRecDepth 8192 in
theorem r7014 : state 7014 = (902,2949485) := link 6 r7008 (by decide)
set_option maxRecDepth 8192 in
theorem r7104 : state 7104 = (910,3005921) := link 90 r7014 (by decide)
set_option maxRecDepth 8192 in
theorem r7128 : state 7128 = (913,3027278) := link 24 r7104 (by decide)
set_option maxRecDepth 8192 in
theorem r7200 : state 7200 = (919,3070274) := link 72 r7128 (by decide)
set_option maxRecDepth 8192 in
theorem r7296 : state 7296 = (929,3142616) := link 96 r7200 (by decide)
set_option maxRecDepth 8192 in
theorem r7370 : state 7370 = (938,3208583) := link 74 r7296 (by decide)
set_option maxRecDepth 8192 in
theorem r7392 : state 7392 = (938,3208583) := link 22 r7370 (by decide)
set_option maxRecDepth 8192 in
theorem r7412 : state 7412 = (940,3223387) := link 20 r7392 (by decide)
set_option maxRecDepth 8192 in
theorem r7482 : state 7482 = (947,3275562) := link 70 r7412 (by decide)
set_option maxRecDepth 8192 in
theorem r7488 : state 7488 = (948,3283049) := link 6 r7482 (by decide)
set_option maxRecDepth 8192 in
theorem r7584 : state 7584 = (963,3396140) := link 96 r7488 (by decide)
set_option maxRecDepth 8192 in
theorem r7640 : state 7640 = (969,3441790) := link 56 r7584 (by decide)
set_option maxRecDepth 8192 in
theorem r7680 : state 7680 = (973,3472424) := link 40 r7640 (by decide)
set_option maxRecDepth 8192 in
theorem r7704 : state 7704 = (978,3510885) := link 24 r7680 (by decide)
set_option maxRecDepth 8192 in
theorem r7776 : state 7776 = (985,3565062) := link 72 r7704 (by decide)
set_option maxRecDepth 8192 in
theorem r7790 : state 7790 = (986,3572851) := link 14 r7776 (by decide)
set_option maxRecDepth 8192 in
theorem r7794 : state 7794 = (987,3580644) := link 4 r7790 (by decide)
set_option maxRecDepth 8192 in
theorem r7872 : state 7872 = (993,3627674) := link 78 r7794 (by decide)
set_option maxRecDepth 8192 in
theorem r7878 : state 7878 = (995,3643424) := link 6 r7872 (by decide)
set_option maxRecDepth 8192 in
theorem r7902 : state 7902 = (998,3667087) := link 24 r7878 (by decide)
set_option maxRecDepth 8192 in
theorem r7938 : state 7938 = (1003,3706710) := link 36 r7902 (by decide)
set_option maxRecDepth 8192 in
theorem r7968 : state 7968 = (1006,3730573) := link 30 r7938 (by decide)
set_option maxRecDepth 8192 in
theorem r8064 : state 8064 = (1013,3786754) := link 96 r7968 (by decide)
set_option maxRecDepth 8192 in
theorem r8082 : state 8082 = (1015,3802904) := link 18 r8064 (by decide)
set_option maxRecDepth 8192 in
theorem r8148 : state 8148 = (1023,3867772) := link 66 r8082 (by decide)
set_option maxRecDepth 8192 in
theorem r8160 : state 8160 = (1023,3867772) := link 12 r8148 (by decide)
set_option maxRecDepth 8192 in
theorem r8222 : state 8222 = (1031,3933290) := link 62 r8160 (by decide)
set_option maxRecDepth 8192 in
theorem r8234 : state 8234 = (1033,3949754) := link 12 r8222 (by decide)
set_option maxRecDepth 8192 in
theorem r8256 : state 8256 = (1035,3966234) := link 22 r8234 (by decide)
set_option maxRecDepth 8192 in
theorem r8292 : state 8292 = (1040,4007617) := link 36 r8256 (by decide)
set_option maxRecDepth 8192 in
theorem r8312 : state 8312 = (1043,4032518) := link 20 r8292 (by decide)
set_option maxRecDepth 8192 in
theorem r8352 : state 8352 = (1045,4049164) := link 40 r8312 (by decide)
set_option maxRecDepth 8192 in
theorem r8364 : state 8364 = (1047,4065880) := link 12 r8352 (by decide)
set_option maxRecDepth 8192 in
theorem r8388 : state 8388 = (1050,4091013) := link 24 r8364 (by decide)
set_option maxRecDepth 8192 in
theorem r8444 : state 8444 = (1056,4141547) := link 56 r8388 (by decide)
set_option maxRecDepth 8192 in
theorem r8448 : state 8448 = (1057,4149994) := link 4 r8444 (by decide)
set_option maxRecDepth 8192 in
theorem r8528 : state 8528 = (1063,4200984) := link 80 r8448 (by decide)
set_option maxRecDepth 8192 in
theorem r8544 : state 8544 = (1066,4226603) := link 16 r8528 (by decide)
set_option maxRecDepth 8192 in
theorem r8564 : state 8564 = (1067,4235166) := link 20 r8544 (by decide)
set_option maxRecDepth 8192 in
theorem r8640 : state 8640 = (1075,4304004) := link 76 r8564 (by decide)
set_option maxRecDepth 8192 in
theorem r8736 : state 8736 = (1088,4416933) := link 96 r8640 (by decide)
set_option maxRecDepth 8192 in
theorem r8748 : state 8748 = (1091,4443158) := link 12 r8736 (by decide)
set_option maxRecDepth 8192 in
theorem r8832 : state 8832 = (1100,4522315) := link 84 r8748 (by decide)
set_option maxRecDepth 8192 in
theorem r8928 : state 8928 = (1109,4602134) := link 96 r8832 (by decide)
set_option maxRecDepth 8192 in
theorem r9014 : state 9014 = (1121,4709822) := link 86 r8928 (by decide)
set_option maxRecDepth 8192 in
theorem r9024 : state 9024 = (1121,4709822) := link 10 r9014 (by decide)
set_option maxRecDepth 8192 in
theorem r9068 : state 9068 = (1127,4764110) := link 44 r9024 (by decide)
set_option maxRecDepth 8192 in
theorem r9120 : state 9120 = (1130,4791413) := link 52 r9068 (by decide)
set_option maxRecDepth 8192 in
theorem r9152 : state 9152 = (1134,4827961) := link 32 r9120 (by decide)
set_option maxRecDepth 8192 in
theorem r9216 : state 9216 = (1142,4901431) := link 64 r9152 (by decide)
set_option maxRecDepth 8192 in
theorem r9312 : state 9312 = (1152,4994061) := link 96 r9216 (by decide)
set_option maxRecDepth 8192 in
theorem r9342 : state 9342 = (1156,5031381) := link 30 r9312 (by decide)
set_option maxRecDepth 8192 in
theorem r9372 : state 9372 = (1159,5059444) := link 30 r9342 (by decide)
set_option maxRecDepth 8192 in
theorem r9392 : state 9392 = (1161,5078212) := link 20 r9372 (by decide)
set_option maxRecDepth 8192 in
theorem r9404 : state 9404 = (1163,5097012) := link 12 r9392 (by decide)
set_option maxRecDepth 8192 in
theorem r9408 : state 9408 = (1163,5097012) := link 4 r9404 (by decide)
set_option maxRecDepth 8192 in
theorem r9420 : state 9420 = (1165,5115844) := link 12 r9408 (by decide)
set_option maxRecDepth 8192 in
theorem r9504 : state 9504 = (1177,5229336) := link 84 r9420 (by decide)
set_option maxRecDepth 8192 in
theorem r9600 : state 9600 = (1184,5296125) := link 96 r9504 (by decide)
set_option maxRecDepth 8192 in
theorem r9614 : state 9614 = (1186,5315339) := link 14 r9600 (by decide)
set_option maxRecDepth 8192 in
theorem r9696 : state 9696 = (1196,5411839) := link 82 r9614 (by decide)
set_option maxRecDepth 8192 in
theorem r9740 : state 9740 = (1201,5460448) := link 44 r9696 (by decide)
set_option maxRecDepth 8192 in
theorem r9792 : state 9792 = (1208,5528835) := link 52 r9740 (by decide)
set_option maxRecDepth 8192 in
theorem r9818 : state 9818 = (1211,5558266) := link 26 r9792 (by decide)
set_option maxRecDepth 8192 in
theorem r9834 : state 9834 = (1213,5577928) := link 16 r9818 (by decide)
set_option maxRecDepth 8192 in
theorem r9888 : state 9888 = (1220,5646975) := link 54 r9834 (by decide)
set_option maxRecDepth 8192 in
theorem r9984 : state 9984 = (1229,5736396) := link 96 r9888 (by decide)
set_option maxRecDepth 8192 in
theorem r10070 : state 10070 = (1236,5806685) := link 86 r9984 (by decide)
set_option maxRecDepth 8192 in
theorem r10080 : state 10080 = (1237,5816764) := link 10 r10070 (by decide)
set_option maxRecDepth 8192 in
theorem r10142 : state 10142 = (1245,5897674) := link 62 r10080 (by decide)
set_option maxRecDepth 8192 in
theorem r10176 : state 10176 = (1249,5938316) := link 34 r10142 (by decide)
set_option maxRecDepth 8192 in
theorem r10260 : state 10260 = (1258,6030303) := link 84 r10176 (by decide)
set_option maxRecDepth 8192 in
theorem r10272 : state 10272 = (1260,6050841) := link 12 r10260 (by decide)
set_option maxRecDepth 8192 in
theorem r10338 : state 10338 = (1269,6143642) := link 66 r10272 (by decide)
set_option maxRecDepth 8192 in
theorem r10368 : state 10368 = (1271,6164342) := link 30 r10338 (by decide)
set_option maxRecDepth 8192 in
theorem r10464 : state 10464 = (1281,6268622) := link 96 r10368 (by decide)
set_option maxRecDepth 8192 in
theorem r10502 : state 10502 = (1285,6310586) := link 38 r10464 (by decide)
set_option maxRecDepth 8192 in
theorem r10560 : state 10560 = (1289,6352718) := link 58 r10502 (by decide)
set_option maxRecDepth 8192 in
theorem r10568 : state 10568 = (1290,6363285) := link 8 r10560 (by decide)
set_option maxRecDepth 8192 in
theorem r10614 : state 10614 = (1295,6416292) := link 46 r10568 (by decide)
set_option maxRecDepth 8192 in
theorem r10656 : state 10656 = (1299,6458840) := link 42 r10614 (by decide)
set_option maxRecDepth 8192 in
theorem r10668 : state 10668 = (1302,6490827) := link 12 r10656 (by decide)
set_option maxRecDepth 8192 in
theorem r10752 : state 10752 = (1310,6576549) := link 84 r10668 (by decide)
set_option maxRecDepth 8192 in
theorem r10772 : state 10772 = (1312,6598073) := link 20 r10752 (by decide)
set_option maxRecDepth 8192 in
theorem r10800 : state 10800 = (1315,6630442) := link 28 r10772 (by decide)
set_option maxRecDepth 8192 in
theorem r10848 : state 10848 = (1318,6662957) := link 48 r10800 (by decide)
set_option maxRecDepth 8192 in
theorem r10944 : state 10944 = (1329,6782748) := link 96 r10848 (by decide)
set_option maxRecDepth 8192 in
theorem r11040 : state 11040 = (1337,6870616) := link 96 r10944 (by decide)
set_option maxRecDepth 8192 in
theorem r11058 : state 11058 = (1339,6892720) := link 18 r11040 (by decide)
set_option maxRecDepth 8192 in
theorem r11070 : state 11070 = (1341,6914848) := link 12 r11058 (by decide)
set_option maxRecDepth 8192 in
theorem r11136 : state 11136 = (1349,7003662) := link 66 r11070 (by decide)
set_option maxRecDepth 8192 in
theorem r11232 : state 11232 = (1357,7093062) := link 96 r11136 (by decide)
set_option maxRecDepth 8192 in
theorem r11252 : state 11252 = (1360,7126795) := link 20 r11232 (by decide)
set_option maxRecDepth 8192 in
theorem r11328 : state 11328 = (1369,7228400) := link 76 r11252 (by decide)
set_option maxRecDepth 8192 in
theorem r11384 : state 11384 = (1374,7285185) := link 56 r11328 (by decide)
set_option maxRecDepth 8192 in
theorem r11412 : state 11412 = (1377,7319388) := link 28 r11384 (by decide)
set_option maxRecDepth 8192 in
theorem r11424 : state 11424 = (1378,7330811) := link 12 r11412 (by decide)
set_option maxRecDepth 8192 in
theorem r11520 : state 11520 = (1389,7457058) := link 96 r11424 (by decide)
set_option maxRecDepth 8192 in
theorem r11550 : state 11550 = (1391,7480134) := link 30 r11520 (by decide)
set_option maxRecDepth 8192 in
theorem r11616 : state 11616 = (1396,7538041) := link 66 r11550 (by decide)
set_option maxRecDepth 8192 in
theorem r11712 : state 11712 = (1405,7643016) := link 96 r11616 (by decide)
set_option maxRecDepth 8192 in
theorem r11780 : state 11780 = (1411,7713482) := link 68 r11712 (by decide)
set_option maxRecDepth 8192 in
theorem r11808 : state 11808 = (1415,7760662) := link 28 r11780 (by decide)
set_option maxRecDepth 8192 in
theorem r11904 : state 11904 = (1426,7891043) := link 96 r11808 (by decide)
set_option maxRecDepth 8192 in
theorem r11924 : state 11924 = (1428,7914875) := link 20 r11904 (by decide)
set_option maxRecDepth 8192 in
theorem r11940 : state 11940 = (1431,7950674) := link 16 r11924 (by decide)
set_option maxRecDepth 8192 in
theorem r12000 : state 12000 = (1438,8034435) := link 60 r11940 (by decide)
set_option maxRecDepth 8192 in
theorem r12044 : state 12044 = (1443,8094574) := link 44 r12000 (by decide)
set_option maxRecDepth 8192 in
theorem r12096 : state 12096 = (1446,8130767) := link 52 r12044 (by decide)
set_option maxRecDepth 8192 in
theorem r12192 : state 12192 = (1457,8264186) := link 96 r12096 (by decide)
set_option maxRecDepth 8192 in
theorem r12288 : state 12288 = (1469,8411098) := link 96 r12192 (by decide)
set_option maxRecDepth 8192 in
theorem r12302 : state 12302 = (1471,8435688) := link 14 r12288 (by decide)
set_option maxRecDepth 8192 in
theorem r12348 : state 12348 = (1475,8485030) := link 46 r12302 (by decide)
set_option maxRecDepth 8192 in
theorem r12384 : state 12384 = (1478,8522159) := link 36 r12348 (by decide)
set_option maxRecDepth 8192 in
theorem r12410 : state 12410 = (1481,8559360) := link 26 r12384 (by decide)
set_option maxRecDepth 8192 in
theorem r12422 : state 12422 = (1483,8584194) := link 12 r12410 (by decide)
set_option maxRecDepth 8192 in
theorem r12434 : state 12434 = (1484,8596627) := link 12 r12422 (by decide)
set_option maxRecDepth 8192 in
theorem r12480 : state 12480 = (1489,8658924) := link 46 r12434 (by decide)
set_option maxRecDepth 8192 in
theorem r12504 : state 12504 = (1493,8708902) := link 24 r12480 (by decide)
set_option maxRecDepth 8192 in
theorem r12548 : state 12548 = (1499,8784084) := link 44 r12504 (by decide)
set_option maxRecDepth 8192 in
theorem r12576 : state 12576 = (1501,8809206) := link 28 r12548 (by decide)
set_option maxRecDepth 8192 in
theorem r12672 : state 12672 = (1514,8973307) := link 96 r12576 (by decide)
set_option maxRecDepth 8192 in
theorem r12698 : state 12698 = (1516,8998693) := link 26 r12672 (by decide)
set_option maxRecDepth 8192 in
theorem r12714 : state 12714 = (1518,9024109) := link 16 r12698 (by decide)
set_option maxRecDepth 8192 in
theorem r12768 : state 12768 = (1523,9087832) := link 54 r12714 (by decide)
set_option maxRecDepth 8192 in
theorem r12810 : state 12810 = (1527,9139012) := link 42 r12768 (by decide)
set_option maxRecDepth 8192 in
theorem r12864 : state 12864 = (1532,9203179) := link 54 r12810 (by decide)
set_option maxRecDepth 8192 in
theorem r12960 : state 12960 = (1543,9345290) := link 96 r12864 (by decide)
set_option maxRecDepth 8192 in
theorem r12968 : state 12968 = (1544,9358257) := link 8 r12960 (by decide)
set_option maxRecDepth 8192 in
theorem r13034 : state 13034 = (1552,9462245) := link 66 r12968 (by decide)
set_option maxRecDepth 8192 in
theorem r13050 : state 13050 = (1555,9501374) := link 16 r13034 (by decide)
set_option maxRecDepth 8192 in
theorem r13056 : state 13056 = (1555,9501374) := link 6 r13050 (by decide)
set_option maxRecDepth 8192 in
theorem r13152 : state 13152 = (1564,9619387) := link 96 r13056 (by decide)
set_option maxRecDepth 8192 in
theorem r13164 : state 13164 = (1566,9645709) := link 12 r13152 (by decide)
set_option maxRecDepth 8192 in
theorem r13248 : state 13248 = (1574,9751333) := link 84 r13164 (by decide)
set_option maxRecDepth 8192 in
theorem r13314 : state 13314 = (1581,9844318) := link 66 r13248 (by decide)
set_option maxRecDepth 8192 in
theorem r13344 : state 13344 = (1585,9897652) := link 30 r13314 (by decide)
set_option maxRecDepth 8192 in
theorem r13440 : state 13440 = (1592,9991445) := link 96 r13344 (by decide)
set_option maxRecDepth 8192 in
theorem r13536 : state 13536 = (1602,10126225) := link 96 r13440 (by decide)
set_option maxRecDepth 8192 in
theorem r13632 : state 13632 = (1611,10248506) := link 96 r13536 (by decide)
set_option maxRecDepth 8192 in
theorem r13670 : state 13670 = (1614,10289457) := link 38 r13632 (by decide)
set_option maxRecDepth 8192 in
theorem r13728 : state 13728 = (1624,10426449) := link 58 r13670 (by decide)
set_option maxRecDepth 8192 in
theorem r13824 : state 13824 = (1633,10550384) := link 96 r13728 (by decide)
set_option maxRecDepth 8192 in
theorem r13920 : state 13920 = (1645,10716880) := link 96 r13824 (by decide)
set_option maxRecDepth 8192 in
theorem r14010 : state 14010 = (1653,10828600) := link 90 r13920 (by decide)
set_option maxRecDepth 8192 in
theorem r14016 : state 14016 = (1654,10842611) := link 6 r14010 (by decide)
set_option maxRecDepth 8192 in
theorem r14112 : state 14112 = (1663,10969210) := link 96 r14016 (by decide)
set_option maxRecDepth 8192 in
theorem r14208 : state 14208 = (1671,11082568) := link 96 r14112 (by decide)
set_option maxRecDepth 8192 in
theorem r14244 : state 14244 = (1673,11111032) := link 36 r14208 (by decide)
set_option maxRecDepth 8192 in
theorem r14304 : state 14304 = (1678,11182409) := link 60 r14244 (by decide)
set_option maxRecDepth 8192 in
theorem r14400 : state 14400 = (1686,11297213) := link 96 r14304 (by decide)
set_option maxRecDepth 8192 in
theorem r14496 : state 14496 = (1698,11470467) := link 96 r14400 (by decide)
set_option maxRecDepth 8192 in
theorem r14592 : state 14592 = (1709,11630474) := link 96 r14496 (by decide)
set_option maxRecDepth 8192 in
theorem r14688 : state 14688 = (1719,11776878) := link 96 r14592 (by decide)
set_option maxRecDepth 8192 in
theorem r14732 : state 14732 = (1724,11850461) := link 44 r14688 (by decide)
set_option maxRecDepth 8192 in
theorem r14784 : state 14784 = (1733,11983298) := link 52 r14732 (by decide)
set_option maxRecDepth 8192 in
theorem r14880 : state 14880 = (1743,12131696) := link 96 r14784 (by decide)
set_option maxRecDepth 8192 in
theorem r14976 : state 14976 = (1753,12280986) := link 96 r14880 (by decide)
set_option maxRecDepth 8192 in
theorem r15072 : state 15072 = (1759,12371144) := link 96 r14976 (by decide)
set_option maxRecDepth 8192 in
theorem r15078 : state 15078 = (1761,12401294) := link 6 r15072 (by decide)
set_option maxRecDepth 8192 in
theorem r15168 : state 15168 = (1771,12552514) := link 90 r15078 (by decide)
set_option maxRecDepth 8192 in
theorem r15264 : state 15264 = (1781,12704706) := link 96 r15168 (by decide)
set_option maxRecDepth 8192 in
theorem r15332 : state 15332 = (1792,12872997) := link 68 r15264 (by decide)
set_option maxRecDepth 8192 in
theorem r15360 : state 15360 = (1794,12903705) := link 28 r15332 (by decide)
set_option maxRecDepth 8192 in
theorem r15456 : state 15456 = (1805,13073164) := link 96 r15360 (by decide)
set_option maxRecDepth 8192 in
theorem r15512 : state 15512 = (1811,13166066) := link 56 r15456 (by decide)
set_option maxRecDepth 8192 in
theorem r15552 : state 15552 = (1814,13212685) := link 40 r15512 (by decide)
set_option maxRecDepth 8192 in
theorem r15602 : state 15602 = (1819,13290578) := link 50 r15552 (by decide)
set_option maxRecDepth 8192 in
theorem r15648 : state 15648 = (1825,13384364) := link 46 r15602 (by decide)
set_option maxRecDepth 8192 in
theorem r15650 : state 15650 = (1826,13400013) := link 2 r15648 (by decide)
set_option maxRecDepth 8192 in
theorem r15744 : state 15744 = (1836,13557041) := link 94 r15650 (by decide)
set_option maxRecDepth 8192 in
theorem r15840 : state 15840 = (1847,13730718) := link 96 r15744 (by decide)
set_option maxRecDepth 8192 in
theorem r15936 : state 15936 = (1857,13889674) := link 96 r15840 (by decide)
set_option maxRecDepth 8192 in
theorem r16032 : state 16032 = (1864,14001513) := link 96 r15936 (by decide)
set_option maxRecDepth 8192 in
theorem r16128 : state 16128 = (1877,14210552) := link 96 r16032 (by decide)
set_option maxRecDepth 8192 in
theorem r16140 : state 16140 = (1878,14226691) := link 12 r16128 (by decide)
set_option maxRecDepth 8192 in
theorem r16224 : state 16224 = (1885,14340024) := link 84 r16140 (by decide)
set_option maxRecDepth 8192 in
theorem r16320 : state 16320 = (1893,14470146) := link 96 r16224 (by decide)
set_option maxRecDepth 8192 in
theorem r16362 : state 16362 = (1897,14535528) := link 42 r16320 (by decide)
set_option maxRecDepth 8192 in
theorem r16416 : state 16416 = (1901,14601052) := link 54 r16362 (by decide)
set_option maxRecDepth 8192 in
theorem r16448 : state 16448 = (1906,14683197) := link 32 r16416 (by decide)
set_option maxRecDepth 8192 in
theorem r16452 : state 16452 = (1907,14699648) := link 4 r16448 (by decide)
set_option maxRecDepth 8192 in
theorem r16512 : state 16512 = (1912,14782039) := link 60 r16452 (by decide)
set_option maxRecDepth 8192 in
theorem r16562 : state 16562 = (1917,14864748) := link 50 r16512 (by decide)
set_option maxRecDepth 8192 in
theorem r16608 : state 16608 = (1921,14931098) := link 46 r16562 (by decide)
set_option maxRecDepth 8192 in
theorem r16650 : state 16650 = (1925,14997630) := link 42 r16608 (by decide)
set_option maxRecDepth 8192 in
theorem r16662 : state 16662 = (1928,15047599) := link 12 r16650 (by decide)
set_option maxRecDepth 8192 in
theorem r16704 : state 16704 = (1933,15131058) := link 42 r16662 (by decide)
set_option maxRecDepth 8192 in
theorem r16800 : state 16800 = (1939,15231584) := link 96 r16704 (by decide)
set_option maxRecDepth 8192 in
theorem r16832 : state 16832 = (1943,15298878) := link 32 r16800 (by decide)
set_option maxRecDepth 8192 in
theorem r16896 : state 16896 = (1948,15383243) := link 64 r16832 (by decide)
set_option maxRecDepth 8192 in
theorem r16938 : state 16938 = (1954,15484763) := link 42 r16896 (by decide)
set_option maxRecDepth 8192 in
theorem r16992 : state 16992 = (1959,15569616) := link 54 r16938 (by decide)
set_option maxRecDepth 8192 in
theorem r17088 : state 17088 = (1969,15739948) := link 96 r16992 (by decide)
set_option maxRecDepth 8192 in
theorem r17108 : state 17108 = (1972,15791247) := link 20 r17088 (by decide)
set_option maxRecDepth 8192 in
theorem r17184 : state 17184 = (1978,15894133) := link 76 r17108 (by decide)
set_option maxRecDepth 8192 in
theorem r17240 : state 17240 = (1985,16014602) := link 56 r17184 (by decide)
set_option maxRecDepth 8192 in
theorem r17280 : state 17280 = (1986,16031859) := link 40 r17240 (by decide)
set_option maxRecDepth 8192 in
theorem r17376 : state 17376 = (1996,16205091) := link 96 r17280 (by decide)
set_option maxRecDepth 8192 in
theorem r17468 : state 17468 = (2008,16414047) := link 92 r17376 (by decide)
set_option maxRecDepth 8192 in
theorem r17472 : state 17472 = (2009,16431518) := link 4 r17468 (by decide)
set_option maxRecDepth 8192 in
theorem r17490 : state 17490 = (2012,16483967) := link 18 r17472 (by decide)
set_option maxRecDepth 8192 in
theorem r17568 : state 17568 = (2018,16589073) := link 78 r17490 (by decide)
set_option maxRecDepth 8192 in
theorem r17664 : state 17664 = (2029,16782746) := link 96 r17568 (by decide)
set_option maxRecDepth 8192 in
theorem r17714 : state 17714 = (2034,16871199) := link 50 r17664 (by decide)
set_option maxRecDepth 8192 in
theorem r17760 : state 17760 = (2038,16942161) := link 46 r17714 (by decide)
set_option maxRecDepth 8192 in
theorem r17808 : state 17808 = (2043,17031092) := link 48 r17760 (by decide)
set_option maxRecDepth 8192 in
theorem r17856 : state 17856 = (2047,17102446) := link 48 r17808 (by decide)
set_option maxRecDepth 8192 in
theorem r17940 : state 17940 = (2057,17281516) := link 84 r17856 (by decide)
set_option maxRecDepth 8192 in
theorem r17952 : state 17952 = (2057,17281516) := link 12 r17940 (by decide)
set_option maxRecDepth 8192 in
theorem r18044 : state 18044 = (2067,17461434) := link 92 r17952 (by decide)
set_option maxRecDepth 8192 in
theorem r18048 : state 18048 = (2068,17479481) := link 4 r18044 (by decide)
set_option maxRecDepth 8192 in
theorem r18128 : state 18128 = (2077,17642280) := link 80 r18048 (by decide)
set_option maxRecDepth 8192 in
theorem r18144 : state 18144 = (2080,17696687) := link 16 r18128 (by decide)
set_option maxRecDepth 8192 in
theorem r18240 : state 18240 = (2090,17878689) := link 96 r18144 (by decide)
set_option maxRecDepth 8192 in
theorem r18336 : state 18336 = (2101,18079856) := link 96 r18240 (by decide)
set_option maxRecDepth 8192 in
theorem r18432 : state 18432 = (2110,18245305) := link 96 r18336 (by decide)
set_option maxRecDepth 8192 in
theorem r18458 : state 18458 = (2115,18337528) := link 26 r18432 (by decide)
set_option maxRecDepth 8192 in
theorem r18528 : state 18528 = (2122,18467027) := link 70 r18458 (by decide)
set_option maxRecDepth 8192 in
theorem r18618 : state 18618 = (2129,18597040) := link 90 r18528 (by decide)
set_option maxRecDepth 8192 in
theorem r18624 : state 18624 = (2129,18597040) := link 6 r18618 (by decide)
set_option maxRecDepth 8192 in
theorem r18720 : state 18720 = (2137,18746512) := link 96 r18624 (by decide)
set_option maxRecDepth 8192 in
theorem r18816 : state 18816 = (2146,18915445) := link 96 r18720 (by decide)
set_option maxRecDepth 8192 in
theorem r18900 : state 18900 = (2150,18990911) := link 84 r18816 (by decide)
set_option maxRecDepth 8192 in
theorem r18912 : state 18912 = (2151,19009822) := link 12 r18900 (by decide)
set_option maxRecDepth 8192 in
theorem r18914 : state 18914 = (2152,19028735) := link 2 r18912 (by decide)
set_option maxRecDepth 8192 in
theorem r19008 : state 19008 = (2159,19161430) := link 94 r18914 (by decide)
set_option maxRecDepth 8192 in
theorem r19088 : state 19088 = (2169,19351960) := link 80 r19008 (by decide)
set_option maxRecDepth 8192 in
theorem r19104 : state 19104 = (2169,19351960) := link 16 r19088 (by decide)
set_option maxRecDepth 8192 in
theorem r19200 : state 19200 = (2176,19486045) := link 96 r19104 (by decide)
set_option maxRecDepth 8192 in
theorem r19214 : state 19214 = (2179,19543676) := link 14 r19200 (by decide)
set_option maxRecDepth 8192 in
theorem r19296 : state 19296 = (2187,19697700) := link 82 r19214 (by decide)
set_option maxRecDepth 8192 in
theorem r19302 : state 19302 = (2188,19717001) := link 6 r19296 (by decide)
set_option maxRecDepth 8192 in
theorem r19392 : state 19392 = (2196,19871873) := link 90 r19302 (by decide)
set_option maxRecDepth 8192 in
theorem r19404 : state 19404 = (2197,19891276) := link 12 r19392 (by decide)
set_option maxRecDepth 8192 in
theorem r19488 : state 19488 = (2211,20163534) := link 84 r19404 (by decide)
set_option maxRecDepth 8192 in
theorem r19584 : state 19584 = (2222,20378489) := link 96 r19488 (by decide)
set_option maxRecDepth 8192 in
theorem r19610 : state 19610 = (2225,20437298) := link 26 r19584 (by decide)
set_option maxRecDepth 8192 in
theorem r19680 : state 19680 = (2226,20456959) := link 70 r19610 (by decide)
set_option maxRecDepth 8192 in
theorem r19776 : state 19776 = (2238,20693641) := link 96 r19680 (by decide)
set_option maxRecDepth 8192 in
theorem r19854 : state 19854 = (2246,20852181) := link 78 r19776 (by decide)
set_option maxRecDepth 8192 in
theorem r19872 : state 19872 = (2248,20891909) := link 18 r19854 (by decide)
set_option maxRecDepth 8192 in
theorem r19968 : state 19968 = (2257,21071258) := link 96 r19872 (by decide)
set_option maxRecDepth 8192 in
theorem r20064 : state 20064 = (2269,21311436) := link 96 r19968 (by decide)
set_option maxRecDepth 8192 in
theorem r20160 : state 20160 = (2280,21532725) := link 96 r20064 (by decide)
set_option maxRecDepth 8192 in
theorem r20256 : state 20256 = (2289,21714552) := link 96 r20160 (by decide)
set_option maxRecDepth 8192 in
theorem r20270 : state 20270 = (2291,21755082) := link 14 r20256 (by decide)
set_option maxRecDepth 8192 in
theorem r20352 : state 20352 = (2298,21897337) := link 82 r20270 (by decide)
set_option maxRecDepth 8192 in
theorem r20354 : state 20354 = (2299,21917690) := link 2 r20352 (by decide)
set_option maxRecDepth 8192 in
theorem r20358 : state 20358 = (2300,21938047) := link 4 r20354 (by decide)
set_option maxRecDepth 8192 in
theorem r20394 : state 20394 = (2304,22019557) := link 36 r20358 (by decide)
set_option maxRecDepth 8192 in
theorem r20448 : state 20448 = (2310,22142089) := link 54 r20394 (by decide)
set_option maxRecDepth 8192 in
theorem r20544 : state 20544 = (2318,22306141) := link 96 r20448 (by decide)
set_option maxRecDepth 8192 in
theorem r20550 : state 20550 = (2319,22326690) := link 6 r20544 (by decide)
set_option maxRecDepth 8192 in
theorem r20640 : state 20640 = (2326,22470873) := link 90 r20550 (by decide)
set_option maxRecDepth 8192 in
theorem r20682 : state 20682 = (2329,22532858) := link 42 r20640 (by decide)
set_option maxRecDepth 8192 in
theorem r20720 : state 20720 = (2333,22615694) := link 38 r20682 (by decide)
set_option maxRecDepth 8192 in
theorem r20736 : state 20736 = (2334,22636425) := link 16 r20720 (by decide)
set_option maxRecDepth 8192 in
theorem r20750 : state 20750 = (2337,22698664) := link 14 r20736 (by decide)
set_option maxRecDepth 8192 in
theorem r20832 : state 20832 = (2344,22844125) := link 82 r20750 (by decide)
set_option maxRecDepth 8192 in
theorem r20928 : state 20928 = (2353,23032090) := link 96 r20832 (by decide)
set_option maxRecDepth 8192 in
theorem r21012 : state 21012 = (2362,23220803) := link 84 r20928 (by decide)
set_option maxRecDepth 8192 in
theorem r21024 : state 21024 = (2366,23304875) := link 12 r21012 (by decide)
set_option maxRecDepth 8192 in
theorem r21032 : state 21032 = (2367,23325906) := link 8 r21024 (by decide)
set_option maxRecDepth 8192 in
theorem r21120 : state 21120 = (2373,23452390) := link 88 r21032 (by decide)
set_option maxRecDepth 8192 in
theorem r21180 : state 21180 = (2381,23621610) := link 60 r21120 (by decide)
set_option maxRecDepth 8192 in
theorem r21216 : state 21216 = (2385,23706392) := link 36 r21180 (by decide)
set_option maxRecDepth 8192 in
theorem r21284 : state 21284 = (2391,23833916) := link 68 r21216 (by decide)
set_option maxRecDepth 8192 in
theorem r21312 : state 21312 = (2391,23833916) := link 28 r21284 (by decide)
set_option maxRecDepth 8192 in
theorem r21408 : state 21408 = (2404,24111611) := link 96 r21312 (by decide)
set_option maxRecDepth 8192 in
theorem r21504 : state 21504 = (2413,24304884) := link 96 r21408 (by decide)
set_option maxRecDepth 8192 in
theorem r21564 : state 21564 = (2420,24455653) := link 60 r21504 (by decide)
set_option maxRecDepth 8192 in
theorem r21600 : state 21600 = (2425,24563574) := link 36 r21564 (by decide)
set_option maxRecDepth 8192 in
theorem r21696 : state 21696 = (2434,24758329) := link 96 r21600 (by decide)
set_option maxRecDepth 8192 in
theorem r21768 : state 21768 = (2442,24932221) := link 72 r21696 (by decide)
set_option maxRecDepth 8192 in
theorem r21792 : state 21792 = (2444,24975781) := link 24 r21768 (by decide)
set_option maxRecDepth 8192 in
theorem r21800 : state 21800 = (2445,24997580) := link 8 r21792 (by decide)
set_option maxRecDepth 8192 in
theorem r21888 : state 21888 = (2455,25216026) := link 88 r21800 (by decide)
set_option maxRecDepth 8192 in
theorem r21962 : state 21962 = (2461,25347600) := link 74 r21888 (by decide)
set_option maxRecDepth 8192 in
theorem r21984 : state 21984 = (2462,25369577) := link 22 r21962 (by decide)
set_option maxRecDepth 8192 in
theorem r22080 : state 22080 = (2475,25656048) := link 96 r21984 (by decide)
set_option maxRecDepth 8192 in
theorem r22112 : state 22112 = (2479,25744452) := link 32 r22080 (by decide)
set_option maxRecDepth 8192 in
theorem r22134 : state 22134 = (2482,25810837) := link 22 r22112 (by decide)
set_option maxRecDepth 8192 in
theorem r22176 : state 22176 = (2487,25921624) := link 42 r22134 (by decide)
set_option maxRecDepth 8192 in
theorem r22272 : state 22272 = (2493,26055012) := link 96 r22176 (by decide)
set_option maxRecDepth 8192 in
theorem r22368 : state 22368 = (2503,26278084) := link 96 r22272 (by decide)
set_option maxRecDepth 8192 in
theorem r22464 : state 22464 = (2512,26479805) := link 96 r22368 (by decide)
set_option maxRecDepth 8192 in
theorem r22560 : state 22560 = (2521,26682414) := link 96 r22464 (by decide)
set_option maxRecDepth 8192 in
theorem r22640 : state 22640 = (2529,26863254) := link 80 r22560 (by decide)
set_option maxRecDepth 8192 in
theorem r22656 : state 22656 = (2531,26908548) := link 16 r22640 (by decide)
set_option maxRecDepth 8192 in
theorem r22752 : state 22752 = (2543,27181088) := link 96 r22656 (by decide)
set_option maxRecDepth 8192 in
theorem r22848 : state 22848 = (2550,27340639) := link 96 r22752 (by decide)
set_option maxRecDepth 8192 in
theorem r22944 : state 22944 = (2560,27569569) := link 96 r22848 (by decide)
set_option maxRecDepth 8192 in
theorem r23030 : state 23030 = (2570,27799567) := link 86 r22944 (by decide)
set_option maxRecDepth 8192 in
theorem r23040 : state 23040 = (2571,27822606) := link 10 r23030 (by decide)
set_option maxRecDepth 8192 in
theorem r23118 : state 23118 = (2581,28053334) := link 78 r23040 (by decide)
set_option maxRecDepth 8192 in
theorem r23132 : state 23132 = (2582,28076465) := link 14 r23118 (by decide)
set_option maxRecDepth 8192 in
theorem r23136 : state 23136 = (2582,28076465) := link 4 r23132 (by decide)
set_option maxRecDepth 8192 in
theorem r23168 : state 23168 = (2585,28145934) := link 32 r23136 (by decide)
set_option maxRecDepth 8192 in
theorem r23228 : state 23228 = (2592,28308333) := link 60 r23168 (by decide)
set_option maxRecDepth 8192 in
theorem r23232 : state 23232 = (2592,28308333) := link 4 r23228 (by decide)
set_option maxRecDepth 8192 in
theorem r23328 : state 23328 = (2601,28517972) := link 96 r23232 (by decide)
set_option maxRecDepth 8192 in
theorem r23424 : state 23424 = (2608,28681557) := link 96 r23328 (by decide)
set_option maxRecDepth 8192 in
theorem r23520 : state 23520 = (2614,28822373) := link 96 r23424 (by decide)
set_option maxRecDepth 8192 in
theorem r23616 : state 23616 = (2627,29128762) := link 96 r23520 (by decide)
set_option maxRecDepth 8192 in
theorem r23670 : state 23670 = (2633,29270606) := link 54 r23616 (by decide)
set_option maxRecDepth 8192 in
theorem r23712 : state 23712 = (2637,29365330) := link 42 r23670 (by decide)
set_option maxRecDepth 8192 in
theorem r23808 : state 23808 = (2647,29602924) := link 96 r23712 (by decide)
set_option maxRecDepth 8192 in
theorem r23904 : state 23904 = (2659,29889204) := link 96 r23808 (by decide)
set_option maxRecDepth 8192 in
theorem r23912 : state 23912 = (2661,29937024) := link 8 r23904 (by decide)
set_option maxRecDepth 8192 in
theorem r24000 : state 24000 = (2668,30104749) := link 88 r23912 (by decide)
set_option maxRecDepth 8192 in
theorem r24096 : state 24096 = (2680,30393303) := link 96 r24000 (by decide)
set_option maxRecDepth 8192 in
theorem r24192 : state 24192 = (2692,30682903) := link 96 r24096 (by decide)
set_option maxRecDepth 8192 in
theorem r24288 : state 24288 = (2700,30876773) := link 96 r24192 (by decide)
set_option maxRecDepth 8192 in
theorem r24330 : state 24330 = (2702,30925419) := link 42 r24288 (by decide)
set_option maxRecDepth 8192 in
theorem r24384 : state 24384 = (2707,31047238) := link 54 r24330 (by decide)
set_option maxRecDepth 8192 in
theorem r24414 : state 24414 = (2710,31120449) := link 30 r24384 (by decide)
set_option maxRecDepth 8192 in
theorem r24470 : state 24470 = (2715,31242640) := link 56 r24414 (by decide)
set_option maxRecDepth 8192 in
theorem r24480 : state 24480 = (2716,31267113) := link 10 r24470 (by decide)
set_option maxRecDepth 8192 in
theorem r24576 : state 24576 = (2725,31487848) := link 96 r24480 (by decide)
set_option maxRecDepth 8192 in
theorem r24672 : state 24672 = (2731,31635636) := link 96 r24576 (by decide)
set_option maxRecDepth 8192 in
theorem r24684 : state 24684 = (2733,31684996) := link 12 r24672 (by decide)
set_option maxRecDepth 8192 in
theorem r24768 : state 24768 = (2740,31858105) := link 84 r24684 (by decide)
set_option maxRecDepth 8192 in
theorem r24864 : state 24864 = (2749,32081506) := link 96 r24768 (by decide)
set_option maxRecDepth 8192 in
theorem r24960 : state 24960 = (2757,32280834) := link 96 r24864 (by decide)
set_option maxRecDepth 8192 in
theorem r25056 : state 25056 = (2766,32505831) := link 96 r24960 (by decide)
set_option maxRecDepth 8192 in
theorem r25118 : state 25118 = (2772,32656373) := link 62 r25056 (by decide)
set_option maxRecDepth 8192 in
theorem r25152 : state 25152 = (2775,32731768) := link 34 r25118 (by decide)
set_option maxRecDepth 8192 in
theorem r25154 : state 25154 = (2776,32756921) := link 2 r25152 (by decide)
set_option maxRecDepth 8192 in
theorem r25248 : state 25248 = (2786,33008971) := link 94 r25154 (by decide)
set_option maxRecDepth 8192 in
theorem r25344 : state 25344 = (2795,33236708) := link 96 r25248 (by decide)
set_option maxRecDepth 8192 in
theorem r25440 : state 25440 = (2804,33465227) := link 96 r25344 (by decide)
set_option maxRecDepth 8192 in
theorem r25448 : state 25448 = (2805,33490674) := link 8 r25440 (by decide)
set_option maxRecDepth 8192 in
theorem r25454 : state 25454 = (2806,33516127) := link 6 r25448 (by decide)
set_option maxRecDepth 8192 in
theorem r25536 : state 25536 = (2811,33643510) := link 82 r25454 (by decide)
set_option maxRecDepth 8192 in
theorem r25602 : state 25602 = (2819,33848078) := link 66 r25536 (by decide)
set_option maxRecDepth 8192 in
theorem r25632 : state 25632 = (2822,33924911) := link 30 r25602 (by decide)
set_option maxRecDepth 8192 in
theorem r25658 : state 25658 = (2826,34027483) := link 26 r25632 (by decide)
set_option maxRecDepth 8192 in
theorem r25728 : state 25728 = (2832,34181615) := link 70 r25658 (by decide)
set_option maxRecDepth 8192 in
theorem r25824 : state 25824 = (2842,34439341) := link 96 r25728 (by decide)
set_option maxRecDepth 8192 in
theorem r25920 : state 25920 = (2851,34672242) := link 96 r25824 (by decide)
set_option maxRecDepth 8192 in
theorem r26016 : state 26016 = (2861,34931888) := link 96 r25920 (by decide)
set_option maxRecDepth 8192 in
theorem r26042 : state 26042 = (2865,35035996) := link 26 r26016 (by decide)
set_option maxRecDepth 8192 in
theorem r26108 : state 26108 = (2869,35140338) := link 66 r26042 (by decide)
set_option maxRecDepth 8192 in
theorem r26112 : state 26112 = (2870,35166449) := link 4 r26108 (by decide)
set_option maxRecDepth 8192 in
theorem r26208 : state 26208 = (2880,35428059) := link 96 r26112 (by decide)
set_option maxRecDepth 8192 in
theorem r26304 : state 26304 = (2890,35690613) := link 96 r26208 (by decide)
set_option maxRecDepth 8192 in
theorem r26400 : state 26400 = (2900,35954153) := link 96 r26304 (by decide)
set_option maxRecDepth 8192 in
theorem r26450 : state 26450 = (2906,36112717) := link 50 r26400 (by decide)
set_option maxRecDepth 8192 in
theorem r26496 : state 26496 = (2909,36192144) := link 46 r26450 (by decide)
set_option maxRecDepth 8192 in
theorem r26592 : state 26592 = (2917,36404476) := link 96 r26496 (by decide)
set_option maxRecDepth 8192 in
theorem r26634 : state 26634 = (2920,36484333) := link 42 r26592 (by decide)
set_option maxRecDepth 8192 in
theorem r26688 : state 26688 = (2926,36644341) := link 54 r26634 (by decide)
set_option maxRecDepth 8192 in
theorem r26778 : state 26778 = (2938,36965031) := link 90 r26688 (by decide)
set_option maxRecDepth 8192 in
theorem r26784 : state 26784 = (2939,36991814) := link 6 r26778 (by decide)
set_option maxRecDepth 8192 in
theorem r26880 : state 26880 = (2948,37233373) := link 96 r26784 (by decide)
set_option maxRecDepth 8192 in
theorem r26976 : state 26976 = (2958,37502599) := link 96 r26880 (by decide)
set_option maxRecDepth 8192 in
theorem r26988 : state 26988 = (2960,37556567) := link 12 r26976 (by decide)
set_option maxRecDepth 8192 in
theorem r27072 : state 27072 = (2968,37772849) := link 84 r26988 (by decide)
set_option maxRecDepth 8192 in
theorem r27168 : state 27168 = (2976,37989679) := link 96 r27072 (by decide)
set_option maxRecDepth 8192 in
theorem r27240 : state 27240 = (2981,38125696) := link 72 r27168 (by decide)
set_option maxRecDepth 8192 in
theorem r27264 : state 27264 = (2984,38207449) := link 24 r27240 (by decide)
set_option maxRecDepth 8192 in
theorem r27360 : state 27360 = (2991,38398526) := link 96 r27264 (by decide)
set_option maxRecDepth 8192 in
theorem r27408 : state 27408 = (2995,38508058) := link 48 r27360 (by decide)
set_option maxRecDepth 8192 in
theorem r27456 : state 27456 = (3000,38645211) := link 48 r27408 (by decide)
set_option maxRecDepth 8192 in
theorem r27552 : state 27552 = (3010,38920311) := link 96 r27456 (by decide)
set_option maxRecDepth 8192 in
theorem r27648 : state 27648 = (3016,39085981) := link 96 r27552 (by decide)
set_option maxRecDepth 8192 in
theorem r27744 : state 27744 = (3026,39363037) := link 96 r27648 (by decide)
set_option maxRecDepth 8192 in
theorem r27794 : state 27794 = (3034,39585203) := link 50 r27744 (by decide)
set_option maxRecDepth 8192 in
theorem r27840 : state 27840 = (3040,39752081) := link 46 r27794 (by decide)
set_option maxRecDepth 8192 in
theorem r27936 : state 27936 = (3047,39947292) := link 96 r27840 (by decide)
set_option maxRecDepth 8192 in
theorem r28028 : state 28028 = (3058,40255031) := link 92 r27936 (by decide)
set_option maxRecDepth 8192 in
theorem r28032 : state 28032 = (3059,40283062) := link 4 r28028 (by decide)
set_option maxRecDepth 8192 in
theorem r28128 : state 28128 = (3069,40563946) := link 96 r28032 (by decide)
set_option maxRecDepth 8192 in
theorem r28182 : state 28182 = (3072,40648441) := link 54 r28128 (by decide)
set_option maxRecDepth 8192 in
theorem r28224 : state 28224 = (3076,40761255) := link 42 r28182 (by decide)
set_option maxRecDepth 8192 in
theorem r28230 : state 28230 = (3077,40789484) := link 6 r28224 (by decide)
set_option maxRecDepth 8192 in
theorem r28320 : state 28320 = (3085,41015844) := link 90 r28230 (by decide)
set_option maxRecDepth 8192 in
theorem r28412 : state 28412 = (3092,41214547) := link 92 r28320 (by decide)
set_option maxRecDepth 8192 in
theorem r28416 : state 28416 = (3092,41214547) := link 4 r28412 (by decide)
set_option maxRecDepth 8192 in
theorem r28440 : state 28440 = (3095,41299848) := link 24 r28416 (by decide)
set_option maxRecDepth 8192 in
theorem r28512 : state 28512 = (3100,41442227) := link 72 r28440 (by decide)
set_option maxRecDepth 8192 in
theorem r28608 : state 28608 = (3114,41842111) := link 96 r28512 (by decide)
set_option maxRecDepth 8192 in
theorem r28704 : state 28704 = (3127,42214638) := link 96 r28608 (by decide)
set_option maxRecDepth 8192 in
theorem r28800 : state 28800 = (3136,42473417) := link 96 r28704 (by decide)
set_option maxRecDepth 8192 in
theorem r28808 : state 28808 = (3137,42502224) := link 8 r28800 (by decide)
set_option maxRecDepth 8192 in
theorem r28896 : state 28896 = (3145,42733010) := link 88 r28808 (by decide)
set_option maxRecDepth 8192 in
theorem r28992 : state 28992 = (3153,42964490) := link 96 r28896 (by decide)
set_option maxRecDepth 8192 in
theorem r29088 : state 29088 = (3162,43225819) := link 96 r28992 (by decide)
set_option maxRecDepth 8192 in
theorem r29148 : state 29148 = (3168,43400587) := link 60 r29088 (by decide)
set_option maxRecDepth 8192 in
theorem r29184 : state 29184 = (3172,43517259) := link 36 r29148 (by decide)
set_option maxRecDepth 8192 in
theorem r29210 : state 29210 = (3176,43634067) := link 26 r29184 (by decide)
set_option maxRecDepth 8192 in
theorem r29222 : state 29222 = (3177,43663288) := link 12 r29210 (by decide)
set_option maxRecDepth 8192 in
theorem r29280 : state 29280 = (3181,43780282) := link 58 r29222 (by decide)
set_option maxRecDepth 8192 in
theorem r29376 : state 29376 = (3190,44044189) := link 96 r29280 (by decide)
set_option maxRecDepth 8192 in
theorem r29472 : state 29472 = (3201,44367744) := link 96 r29376 (by decide)
set_option maxRecDepth 8192 in
theorem r29474 : state 29474 = (3202,44397217) := link 2 r29472 (by decide)
set_option maxRecDepth 8192 in
theorem r29568 : state 29568 = (3208,44574363) := link 94 r29474 (by decide)
set_option maxRecDepth 8192 in
theorem r29664 : state 29664 = (3218,44870449) := link 96 r29568 (by decide)
set_option maxRecDepth 8192 in
theorem r29684 : state 29684 = (3221,44959472) := link 20 r29664 (by decide)
set_option maxRecDepth 8192 in
theorem r29760 : state 29760 = (3226,45108165) := link 76 r29684 (by decide)
set_option maxRecDepth 8192 in
theorem r29856 : state 29856 = (3233,45316858) := link 96 r29760 (by decide)
set_option maxRecDepth 8192 in
theorem r29952 : state 29952 = (3242,45585933) := link 96 r29856 (by decide)
set_option maxRecDepth 8192 in
theorem r30048 : state 30048 = (3249,45795964) := link 96 r29952 (by decide)
set_option maxRecDepth 8192 in
theorem r30144 : state 30144 = (3261,46157224) := link 96 r30048 (by decide)
set_option maxRecDepth 8192 in
theorem r30240 : state 30240 = (3269,46398756) := link 96 r30144 (by decide)
set_option maxRecDepth 8192 in
theorem r30336 : state 30336 = (3279,46701604) := link 96 r30240 (by decide)
set_option maxRecDepth 8192 in
theorem r30432 : state 30432 = (3287,46944700) := link 96 r30336 (by decide)
set_option maxRecDepth 8192 in
theorem r30528 : state 30528 = (3295,47188592) := link 96 r30432 (by decide)
set_option maxRecDepth 8192 in
theorem r30624 : state 30624 = (3302,47402499) := link 96 r30528 (by decide)
set_option maxRecDepth 8192 in
theorem r30720 : state 30720 = (3314,47770577) := link 96 r30624 (by decide)
set_option maxRecDepth 8192 in
theorem r30816 : state 30816 = (3321,47985990) := link 96 r30720 (by decide)
set_option maxRecDepth 8192 in
theorem r30854 : state 30854 = (3327,48171020) := link 38 r30816 (by decide)
set_option maxRecDepth 8192 in
theorem r30912 : state 30912 = (3333,48356304) := link 58 r30854 (by decide)
set_option maxRecDepth 8192 in
theorem r31008 : state 31008 = (3340,48572993) := link 96 r30912 (by decide)
set_option maxRecDepth 8192 in
theorem r31104 : state 31104 = (3350,48883531) := link 96 r31008 (by decide)
set_option maxRecDepth 8192 in
theorem r31152 : state 31152 = (3355,49039212) := link 48 r31104 (by decide)
set_option maxRecDepth 8192 in
theorem r31200 : state 31200 = (3362,49257447) := link 48 r31152 (by decide)
set_option maxRecDepth 8192 in
theorem r31268 : state 31268 = (3371,49538632) := link 68 r31200 (by decide)
set_option maxRecDepth 8192 in
theorem r31296 : state 31296 = (3373,49601180) := link 28 r31268 (by decide)
set_option maxRecDepth 8192 in
theorem r31392 : state 31392 = (3383,49914638) := link 96 r31296 (by decide)
set_option maxRecDepth 8192 in
theorem r31488 : state 31488 = (3388,50071855) := link 96 r31392 (by decide)
set_option maxRecDepth 8192 in
theorem r31568 : state 31568 = (3397,50355614) := link 80 r31488 (by decide)
set_option maxRecDepth 8192 in
theorem r31584 : state 31584 = (3399,50418770) := link 16 r31568 (by decide)
set_option maxRecDepth 8192 in
theorem r31602 : state 31602 = (3400,50450371) := link 18 r31584 (by decide)
set_option maxRecDepth 8192 in
theorem r31680 : state 31680 = (3407,50671884) := link 78 r31602 (by decide)
set_option maxRecDepth 8192 in
theorem r31776 : state 31776 = (3417,50989202) := link 96 r31680 (by decide)
set_option maxRecDepth 8192 in
theorem r31872 : state 31872 = (3423,51180166) := link 96 r31776 (by decide)
set_option maxRecDepth 8192 in
theorem r31968 : state 31968 = (3429,51371640) := link 96 r31872 (by decide)
set_option maxRecDepth 8192 in
theorem r32064 : state 32064 = (3440,51723883) := link 96 r31968 (by decide)
set_option maxRecDepth 8192 in
theorem r32084 : state 32084 = (3443,51820112) := link 20 r32064 (by decide)
set_option maxRecDepth 8192 in
theorem r32160 : state 32160 = (3450,52044979) := link 76 r32084 (by decide)
set_option maxRecDepth 8192 in
theorem r32256 : state 32256 = (3459,52334852) := link 96 r32160 (by decide)
set_option maxRecDepth 8192 in
theorem r32352 : state 32352 = (3469,52657890) := link 96 r32256 (by decide)
set_option maxRecDepth 8192 in
theorem r32354 : state 32354 = (3470,52690243) := link 2 r32352 (by decide)
set_option maxRecDepth 8192 in
theorem r32370 : state 32370 = (3473,52787334) := link 16 r32354 (by decide)
set_option maxRecDepth 8192 in
theorem r32448 : state 32448 = (3483,53111424) := link 78 r32370 (by decide)
set_option maxRecDepth 8192 in
theorem r32544 : state 32544 = (3492,53403969) := link 96 r32448 (by decide)
set_option maxRecDepth 8192 in
theorem r32604 : state 32604 = (3499,53632004) := link 60 r32544 (by decide)
set_option maxRecDepth 8192 in
theorem r32640 : state 32640 = (3503,53762478) := link 36 r32604 (by decide)
set_option maxRecDepth 8192 in
theorem r32736 : state 32736 = (3511,54024014) := link 96 r32640 (by decide)
set_option maxRecDepth 8192 in
theorem r32790 : state 32790 = (3516,54187885) := link 54 r32736 (by decide)
set_option maxRecDepth 8192 in
theorem r32832 : state 32832 = (3520,54319117) := link 42 r32790 (by decide)
set_option maxRecDepth 8192 in
theorem r32928 : state 32928 = (3528,54582125) := link 96 r32832 (by decide)
set_option maxRecDepth 8192 in
theorem r33024 : state 33024 = (3540,54977833) := link 96 r32928 (by decide)
set_option maxRecDepth 8192 in
theorem r33120 : state 33120 = (3551,55341658) := link 96 r33024 (by decide)
set_option maxRecDepth 8192 in
theorem r33216 : state 33216 = (3560,55640283) := link 96 r33120 (by decide)
set_option maxRecDepth 8192 in
theorem r33312 : state 33312 = (3566,55839941) := link 96 r33216 (by decide)
set_option maxRecDepth 8192 in
theorem r33408 : state 33408 = (3577,56206840) := link 96 r33312 (by decide)
set_option maxRecDepth 8192 in
theorem r33462 : state 33462 = (3582,56374007) := link 54 r33408 (by decide)
set_option maxRecDepth 8192 in
theorem r33470 : state 33470 = (3583,56407476) := link 8 r33462 (by decide)
set_option maxRecDepth 8192 in
theorem r33504 : state 33504 = (3587,56541438) := link 34 r33470 (by decide)
set_option maxRecDepth 8192 in
theorem r33564 : state 33564 = (3592,56709131) := link 60 r33504 (by decide)
set_option maxRecDepth 8192 in
theorem r33600 : state 33600 = (3598,56910633) := link 36 r33564 (by decide)
set_option maxRecDepth 8192 in
theorem r33614 : state 33614 = (3600,56977847) := link 14 r33600 (by decide)
set_option maxRecDepth 8192 in
theorem r33696 : state 33696 = (3608,57246939) := link 82 r33614 (by decide)
set_option maxRecDepth 8192 in
theorem r33740 : state 33740 = (3612,57381815) := link 44 r33696 (by decide)
set_option maxRecDepth 8192 in
theorem r33792 : state 33792 = (3619,57618172) := link 52 r33740 (by decide)
set_option maxRecDepth 8192 in
theorem r33888 : state 33888 = (3628,57922687) := link 96 r33792 (by decide)
set_option maxRecDepth 8192 in
theorem r33984 : state 33984 = (3637,58228040) := link 96 r33888 (by decide)
set_option maxRecDepth 8192 in
theorem r34080 : state 34080 = (3644,58466277) := link 96 r33984 (by decide)
set_option maxRecDepth 8192 in
theorem r34176 : state 34176 = (3652,58739431) := link 96 r34080 (by decide)
set_option maxRecDepth 8192 in
theorem r34272 : state 34272 = (3661,59047526) := link 96 r34176 (by decide)
set_option maxRecDepth 8192 in
theorem r34314 : state 34314 = (3667,59253296) := link 42 r34272 (by decide)
set_option maxRecDepth 8192 in
theorem r34368 : state 34368 = (3673,59459358) := link 54 r34314 (by decide)
set_option maxRecDepth 8192 in
theorem r34464 : state 34464 = (3680,59700257) := link 96 r34368 (by decide)
set_option maxRecDepth 8192 in
theorem r34560 : state 34560 = (3692,60114339) := link 96 r34464 (by decide)
set_option maxRecDepth 8192 in
theorem r34656 : state 34656 = (3701,60425856) := link 96 r34560 (by decide)
set_option maxRecDepth 8192 in
theorem r34752 : state 34752 = (3711,60772894) := link 96 r34656 (by decide)
set_option maxRecDepth 8192 in
theorem r34848 : state 34848 = (3720,61086111) := link 96 r34752 (by decide)
set_option maxRecDepth 8192 in
theorem r34944 : state 34944 = (3728,61365259) := link 96 r34848 (by decide)
set_option maxRecDepth 8192 in
theorem r35040 : state 35040 = (3734,61575163) := link 96 r34944 (by decide)
set_option maxRecDepth 8192 in
theorem r35136 : state 35136 = (3746,61996211) := link 96 r35040 (by decide)
set_option maxRecDepth 8192 in
theorem r35232 : state 35232 = (3754,62277633) := link 96 r35136 (by decide)
set_option maxRecDepth 8192 in
theorem r35328 : state 35328 = (3764,62630537) := link 96 r35232 (by decide)
set_option maxRecDepth 8192 in
theorem r35424 : state 35424 = (3773,62949016) := link 96 r35328 (by decide)
set_option maxRecDepth 8192 in
theorem r35520 : state 35520 = (3780,63197317) := link 96 r35424 (by decide)
set_option maxRecDepth 8192 in
theorem r35616 : state 35616 = (3792,63624035) := link 96 r35520 (by decide)
set_option maxRecDepth 8192 in
theorem r35712 : state 35712 = (3795,63731000) := link 96 r35616 (by decide)
set_option maxRecDepth 8192 in
theorem r35808 : state 35808 = (3804,64052891) := link 96 r35712 (by decide)
set_option maxRecDepth 8192 in
theorem r35870 : state 35870 = (3811,64303790) := link 62 r35808 (by decide)
set_option maxRecDepth 8192 in
theorem r35904 : state 35904 = (3814,64411465) := link 34 r35870 (by decide)
set_option maxRecDepth 8192 in
theorem r35924 : state 35924 = (3816,64483299) := link 20 r35904 (by decide)
set_option maxRecDepth 8192 in
theorem r36000 : state 36000 = (3824,64771067) := link 76 r35924 (by decide)
set_option maxRecDepth 8192 in
theorem r36008 : state 36008 = (3825,64807074) := link 8 r36000 (by decide)
set_option maxRecDepth 8192 in
theorem r36096 : state 36096 = (3833,65095436) := link 88 r36008 (by decide)
set_option maxRecDepth 8192 in
theorem r36192 : state 36192 = (3842,65420707) := link 96 r36096 (by decide)
set_option maxRecDepth 8192 in
theorem r36288 : state 36288 = (3850,65710663) := link 96 r36192 (by decide)
set_option maxRecDepth 8192 in
theorem r36384 : state 36384 = (3860,66073987) := link 96 r36288 (by decide)
set_option maxRecDepth 8192 in
theorem r36480 : state 36480 = (3868,66365605) := link 96 r36384 (by decide)
set_option maxRecDepth 8192 in
theorem r36576 : state 36576 = (3878,66730959) := link 96 r36480 (by decide)
set_option maxRecDepth 8192 in
theorem r36672 : state 36672 = (3887,67060568) := link 96 r36576 (by decide)
set_option maxRecDepth 8192 in
theorem r36768 : state 36768 = (3898,67464475) := link 96 r36672 (by decide)
set_option maxRecDepth 8192 in
theorem r36864 : state 36864 = (3908,67832573) := link 96 r36768 (by decide)
set_option maxRecDepth 8192 in
theorem r36900 : state 36900 = (3912,67980107) := link 36 r36864 (by decide)
set_option maxRecDepth 8192 in
theorem r36960 : state 36960 = (3920,68275513) := link 60 r36900 (by decide)
set_option maxRecDepth 8192 in
theorem r37056 : state 37056 = (3929,68608606) := link 96 r36960 (by decide)
set_option maxRecDepth 8192 in
theorem r37152 : state 37152 = (3936,68868287) := link 96 r37056 (by decide)
set_option maxRecDepth 8192 in
theorem r37202 : state 37202 = (3942,69091387) := link 50 r37152 (by decide)
set_option maxRecDepth 8192 in
theorem r37248 : state 37248 = (3945,69203070) := link 46 r37202 (by decide)
set_option maxRecDepth 8192 in
theorem r37344 : state 37344 = (3954,69538799) := link 96 r37248 (by decide)
set_option maxRecDepth 8192 in
theorem r37440 : state 37440 = (3962,69837857) := link 96 r37344 (by decide)
set_option maxRecDepth 8192 in
theorem r37508 : state 37508 = (3970,70137681) := link 68 r37440 (by decide)
set_option maxRecDepth 8192 in
theorem r37536 : state 37536 = (3973,70250238) := link 28 r37508 (by decide)
set_option maxRecDepth 8192 in
theorem r37632 : state 37632 = (3985,70701128) := link 96 r37536 (by decide)
set_option maxRecDepth 8192 in
theorem r37728 : state 37728 = (3994,71040173) := link 96 r37632 (by decide)
set_option maxRecDepth 8192 in
theorem r37824 : state 37824 = (4000,71266907) := link 96 r37728 (by decide)
set_option maxRecDepth 8192 in
theorem r37920 : state 37920 = (4009,71607742) := link 96 r37824 (by decide)
set_option maxRecDepth 8192 in
theorem r38016 : state 38016 = (4018,71949559) := link 96 r37920 (by decide)
set_option maxRecDepth 8192 in
theorem r38112 : state 38112 = (4023,72139850) := link 96 r38016 (by decide)
set_option maxRecDepth 8192 in
theorem r38208 : state 38208 = (4033,72521498) := link 96 r38112 (by decide)
set_option maxRecDepth 8192 in
theorem r38304 : state 38304 = (4043,72904128) := link 96 r38208 (by decide)
set_option maxRecDepth 8192 in
theorem r38400 : state 38400 = (4052,73249247) := link 96 r38304 (by decide)
set_option maxRecDepth 8192 in
theorem r38496 : state 38496 = (4058,73479947) := link 96 r38400 (by decide)
set_option maxRecDepth 8192 in
theorem r38592 : state 38592 = (4064,73711245) := link 96 r38496 (by decide)
set_option maxRecDepth 8192 in
theorem r38688 : state 38688 = (4075,74136250) := link 96 r38592 (by decide)
set_option maxRecDepth 8192 in
theorem r38784 : state 38784 = (4087,74601008) := link 96 r38688 (by decide)
set_option maxRecDepth 8192 in
theorem r38880 : state 38880 = (4096,74950547) := link 96 r38784 (by decide)
set_option maxRecDepth 8192 in
theorem r38976 : state 38976 = (4105,75300918) := link 96 r38880 (by decide)
set_option maxRecDepth 8192 in
theorem r39072 : state 39072 = (4112,75574061) := link 96 r38976 (by decide)
set_option maxRecDepth 8192 in
theorem r39168 : state 39168 = (4124,76043521) := link 96 r39072 (by decide)
set_option maxRecDepth 8192 in
theorem r39192 : state 39192 = (4126,76121893) := link 24 r39168 (by decide)
set_option maxRecDepth 8192 in
theorem r39264 : state 39264 = (4135,76474938) := link 72 r39192 (by decide)
set_option maxRecDepth 8192 in
theorem r39360 : state 39360 = (4143,76789528) := link 96 r39264 (by decide)
set_option maxRecDepth 8192 in
theorem r39410 : state 39410 = (4149,77025828) := link 50 r39360 (by decide)
set_option maxRecDepth 8192 in
theorem r39456 : state 39456 = (4153,77183580) := link 46 r39410 (by decide)
set_option maxRecDepth 8192 in
theorem r39552 : state 39552 = (4161,77499676) := link 96 r39456 (by decide)
set_option maxRecDepth 8192 in
theorem r39648 : state 39648 = (4168,77776869) := link 96 r39552 (by decide)
set_option maxRecDepth 8192 in
theorem r39744 : state 39744 = (4177,78134136) := link 96 r39648 (by decide)
set_option maxRecDepth 8192 in
theorem r39840 : state 39840 = (4187,78532100) := link 96 r39744 (by decide)
set_option maxRecDepth 8192 in
theorem r39936 : state 39936 = (4197,78930854) := link 96 r39840 (by decide)
set_option maxRecDepth 8192 in
theorem r40032 : state 40032 = (4206,79290719) := link 96 r39936 (by decide)
set_option maxRecDepth 8192 in
theorem r40094 : state 40094 = (4211,79491038) := link 62 r40032 (by decide)
set_option maxRecDepth 8192 in
theorem r40128 : state 40128 = (4215,79651498) := link 34 r40094 (by decide)
set_option maxRecDepth 8192 in
theorem r40224 : state 40224 = (4224,80013035) := link 96 r40128 (by decide)
set_option maxRecDepth 8192 in
theorem r40320 : state 40320 = (4231,80294846) := link 96 r40224 (by decide)
set_option maxRecDepth 8192 in
theorem r40416 : state 40416 = (4236,80496645) := link 96 r40320 (by decide)
set_option maxRecDepth 8192 in
theorem r40512 : state 40512 = (4247,80941756) := link 96 r40416 (by decide)
set_option maxRecDepth 8192 in
theorem r40608 : state 40608 = (4256,81306785) := link 96 r40512 (by decide)
set_option maxRecDepth 8192 in
theorem r40704 : state 40704 = (4263,81591386) := link 96 r40608 (by decide)
set_option maxRecDepth 8192 in
theorem r40800 : state 40800 = (4270,81876665) := link 96 r40704 (by decide)
set_option maxRecDepth 8192 in
theorem r40824 : state 40824 = (4274,82039921) := link 24 r40800 (by decide)
set_option maxRecDepth 8192 in
theorem r40896 : state 40896 = (4282,82366769) := link 72 r40824 (by decide)
set_option maxRecDepth 8192 in
theorem r40992 : state 40992 = (4290,82694251) := link 96 r40896 (by decide)
set_option maxRecDepth 8192 in
theorem r41078 : state 41078 = (4299,83063566) := link 86 r40992 (by decide)
set_option maxRecDepth 8192 in
theorem r41088 : state 41088 = (4300,83104647) := link 10 r41078 (by decide)
set_option maxRecDepth 8192 in
theorem r41162 : state 41162 = (4307,83392602) := link 74 r41088 (by decide)
set_option maxRecDepth 8192 in
theorem r41184 : state 41184 = (4310,83516141) := link 22 r41162 (by decide)
set_option maxRecDepth 8192 in
theorem r41280 : state 41280 = (4322,84010891) := link 96 r41184 (by decide)
set_option maxRecDepth 8192 in
theorem r41342 : state 41342 = (4326,84176145) := link 62 r41280 (by decide)
set_option maxRecDepth 8192 in
theorem r41376 : state 41376 = (4328,84258853) := link 34 r41342 (by decide)
set_option maxRecDepth 8192 in
theorem r41472 : state 41472 = (4337,84631596) := link 96 r41376 (by decide)
set_option maxRecDepth 8192 in
theorem r41568 : state 41568 = (4346,85005257) := link 96 r41472 (by decide)
set_option maxRecDepth 8192 in
theorem r41664 : state 41664 = (4359,85546312) := link 96 r41568 (by decide)
set_option maxRecDepth 8192 in
theorem r41760 : state 41760 = (4366,85838293) := link 96 r41664 (by decide)
set_option maxRecDepth 8192 in
theorem r41856 : state 41856 = (4375,86214568) := link 96 r41760 (by decide)
set_option maxRecDepth 8192 in
theorem r41912 : state 41912 = (4382,86507801) := link 56 r41856 (by decide)
set_option maxRecDepth 8192 in
theorem r41952 : state 41952 = (4385,86633616) := link 40 r41912 (by decide)
set_option maxRecDepth 8192 in
theorem r42048 : state 42048 = (4397,87137532) := link 96 r41952 (by decide)
set_option maxRecDepth 8192 in
theorem r42144 : state 42144 = (4405,87474280) := link 96 r42048 (by decide)
set_option maxRecDepth 8192 in
theorem r42188 : state 42188 = (4410,87685153) := link 44 r42144 (by decide)
set_option maxRecDepth 8192 in
theorem r42240 : state 42240 = (4417,87980662) := link 52 r42188 (by decide)
set_option maxRecDepth 8192 in
theorem r42336 : state 42336 = (4425,88319036) := link 96 r42240 (by decide)
set_option maxRecDepth 8192 in
theorem r42408 : state 42408 = (4434,88700431) := link 72 r42336 (by decide)
set_option maxRecDepth 8192 in
theorem r42432 : state 42432 = (4435,88742840) := link 24 r42408 (by decide)
set_option maxRecDepth 8192 in
theorem r42528 : state 42528 = (4448,89294911) := link 96 r42432 (by decide)
set_option maxRecDepth 8192 in
theorem r42624 : state 42624 = (4455,89592918) := link 96 r42528 (by decide)
set_option maxRecDepth 8192 in
theorem r42644 : state 42644 = (4457,89678202) := link 20 r42624 (by decide)
set_option maxRecDepth 8192 in
theorem r42720 : state 42720 = (4467,90105096) := link 76 r42644 (by decide)
set_option maxRecDepth 8192 in
theorem r42816 : state 42816 = (4476,90489971) := link 96 r42720 (by decide)
set_option maxRecDepth 8192 in
theorem r42912 : state 42912 = (4485,90875676) := link 96 r42816 (by decide)
set_option maxRecDepth 8192 in
theorem r43008 : state 43008 = (4495,91305260) := link 96 r42912 (by decide)
set_option maxRecDepth 8192 in
theorem r43104 : state 43104 = (4504,91692755) := link 96 r43008 (by decide)
set_option maxRecDepth 8192 in
theorem r43200 : state 43200 = (4510,91951681) := link 96 r43104 (by decide)
set_option maxRecDepth 8192 in
theorem r43296 : state 43296 = (4518,92297655) := link 96 r43200 (by decide)
set_option maxRecDepth 8192 in
theorem r43392 : state 43392 = (4523,92514330) := link 96 r43296 (by decide)
set_option maxRecDepth 8192 in
theorem r43488 : state 43488 = (4533,92948684) := link 96 r43392 (by decide)
set_option maxRecDepth 8192 in
theorem r43584 : state 43584 = (4540,93253513) := link 96 r43488 (by decide)
set_option maxRecDepth 8192 in
theorem r43680 : state 43680 = (4551,93733420) := link 96 r43584 (by decide)
set_option maxRecDepth 8192 in
theorem r43776 : state 43776 = (4557,93995772) := link 96 r43680 (by decide)
set_option maxRecDepth 8192 in
theorem r43872 : state 43872 = (4566,94390003) := link 96 r43776 (by decide)
set_option maxRecDepth 8192 in
theorem r43892 : state 43892 = (4568,94477783) := link 20 r43872 (by decide)
set_option maxRecDepth 8192 in
theorem r43968 : state 43968 = (4574,94741447) := link 76 r43892 (by decide)
set_option maxRecDepth 8192 in
theorem r43992 : state 43992 = (4578,94917367) := link 24 r43968 (by decide)
set_option maxRecDepth 8192 in
theorem r44064 : state 44064 = (4586,95269611) := link 72 r43992 (by decide)
set_option maxRecDepth 8192 in
theorem r44160 : state 44160 = (4596,95710731) := link 96 r44064 (by decide)
set_option maxRecDepth 8192 in
theorem r44256 : state 44256 = (4604,96064351) := link 96 r44160 (by decide)
set_option maxRecDepth 8192 in
theorem r44270 : state 44270 = (4608,96241407) := link 14 r44256 (by decide)
set_option maxRecDepth 8192 in
theorem r44352 : state 44352 = (4613,96462884) := link 82 r44270 (by decide)
set_option maxRecDepth 8192 in
theorem r44448 : state 44448 = (4619,96729182) := link 96 r44352 (by decide)
set_option maxRecDepth 8192 in
theorem r44520 : state 44520 = (4627,97085082) := link 72 r44448 (by decide)
set_option maxRecDepth 8192 in
theorem r44544 : state 44544 = (4631,97263226) := link 24 r44520 (by decide)
set_option maxRecDepth 8192 in
theorem r44640 : state 44640 = (4639,97619998) := link 96 r44544 (by decide)
set_option maxRecDepth 8192 in
theorem r44736 : state 44736 = (4649,98066804) := link 96 r44640 (by decide)
set_option maxRecDepth 8192 in
theorem r44832 : state 44832 = (4658,98469833) := link 96 r44736 (by decide)
set_option maxRecDepth 8192 in
theorem r44928 : state 44928 = (4668,98918645) := link 96 r44832 (by decide)
set_option maxRecDepth 8192 in
theorem r45024 : state 45024 = (4677,99323420) := link 96 r44928 (by decide)
set_option maxRecDepth 8192 in
theorem r45120 : state 45120 = (4682,99548813) := link 96 r45024 (by decide)
set_option maxRecDepth 8192 in
theorem r45128 : state 45128 = (4684,99639061) := link 8 r45120 (by decide)
set_option maxRecDepth 8192 in
theorem r45216 : state 45216 = (4692,100000377) := link 88 r45128 (by decide)
set_option maxRecDepth 8192 in
theorem r45312 : state 45312 = (4700,100362549) := link 96 r45216 (by decide)
set_option maxRecDepth 8192 in
theorem r45344 : state 45344 = (4706,100634535) := link 32 r45312 (by decide)
set_option maxRecDepth 8192 in
theorem r45408 : state 45408 = (4710,100816065) := link 64 r45344 (by decide)
set_option maxRecDepth 8192 in
theorem r45434 : state 45434 = (4713,100952338) := link 26 r45408 (by decide)
set_option maxRecDepth 8192 in
theorem r45504 : state 45504 = (4718,101179749) := link 70 r45434 (by decide)
set_option maxRecDepth 8192 in
theorem r45590 : state 45590 = (4726,101544201) := link 86 r45504 (by decide)
set_option maxRecDepth 8192 in
theorem r45600 : state 45600 = (4727,101589800) := link 10 r45590 (by decide)
set_option maxRecDepth 8192 in
theorem r45696 : state 45696 = (4735,101955052) := link 96 r45600 (by decide)
set_option maxRecDepth 8192 in
theorem r45792 : state 45792 = (4743,102321010) := link 96 r45696 (by decide)
set_option maxRecDepth 8192 in
theorem r45888 : state 45888 = (4753,102779444) := link 96 r45792 (by decide)
set_option maxRecDepth 8192 in
theorem r45984 : state 45984 = (4760,103101091) := link 96 r45888 (by decide)
set_option maxRecDepth 8192 in
theorem r46080 : state 46080 = (4767,103423362) := link 96 r45984 (by decide)
set_option maxRecDepth 8192 in
theorem r46176 : state 46176 = (4776,103838493) := link 96 r46080 (by decide)
set_option maxRecDepth 8192 in
theorem r46272 : state 46272 = (4785,104254460) := link 96 r46176 (by decide)
set_option maxRecDepth 8192 in
theorem r46368 : state 46368 = (4794,104671293) := link 96 r46272 (by decide)
set_option maxRecDepth 8192 in
theorem r46464 : state 46464 = (4802,105042719) := link 96 r46368 (by decide)
set_option maxRecDepth 8192 in
theorem r46560 : state 46560 = (4811,105461304) := link 96 r46464 (by decide)
set_option maxRecDepth 8192 in
theorem r46656 : state 46656 = (4821,105927408) := link 96 r46560 (by decide)
set_option maxRecDepth 8192 in
theorem r46752 : state 46752 = (4831,106394460) := link 96 r46656 (by decide)
set_option maxRecDepth 8192 in
theorem r46848 : state 46848 = (4840,106815671) := link 96 r46752 (by decide)
set_option maxRecDepth 8192 in
theorem r46944 : state 46944 = (4848,107190771) := link 96 r46848 (by decide)
set_option maxRecDepth 8192 in
theorem r47040 : state 47040 = (4852,107378735) := link 96 r46944 (by decide)
set_option maxRecDepth 8192 in
theorem r47136 : state 47136 = (4862,107849605) := link 96 r47040 (by decide)
set_option maxRecDepth 8192 in
theorem r47232 : state 47232 = (4870,108226959) := link 96 r47136 (by decide)
set_option maxRecDepth 8192 in
theorem r47328 : state 47328 = (4880,108699801) := link 96 r47232 (by decide)
set_option maxRecDepth 8192 in
theorem r47424 : state 47424 = (4890,109173607) := link 96 r47328 (by decide)
set_option maxRecDepth 8192 in
theorem r47520 : state 47520 = (4898,109553447) := link 96 r47424 (by decide)
set_option maxRecDepth 8192 in
theorem r47616 : state 47616 = (4908,110029083) := link 96 r47520 (by decide)
set_option maxRecDepth 8192 in
theorem r47712 : state 47712 = (4918,110505735) := link 96 r47616 (by decide)
set_option maxRecDepth 8192 in
theorem r47808 : state 47808 = (4928,110983337) := link 96 r47712 (by decide)
set_option maxRecDepth 8192 in
theorem r47904 : state 47904 = (4936,111366155) := link 96 r47808 (by decide)
set_option maxRecDepth 8192 in
theorem r48000 : state 48000 = (4946,111845643) := link 96 r47904 (by decide)
set_option maxRecDepth 8192 in
theorem r48096 : state 48096 = (4953,112182004) := link 96 r48000 (by decide)
set_option maxRecDepth 8192 in
theorem r48192 : state 48192 = (4961,112567170) := link 96 r48096 (by decide)
set_option maxRecDepth 8192 in
theorem r48288 : state 48288 = (4969,112953078) := link 96 r48192 (by decide)
set_option maxRecDepth 8192 in
theorem r48384 : state 48384 = (4977,113339786) := link 96 r48288 (by decide)
set_option maxRecDepth 8192 in
theorem r48464 : state 48464 = (4984,113678761) := link 80 r48384 (by decide)
set_option maxRecDepth 8192 in
theorem r48480 : state 48480 = (4986,113775713) := link 16 r48464 (by decide)
set_option maxRecDepth 8192 in
theorem r48576 : state 48576 = (4997,114309466) := link 96 r48480 (by decide)
set_option maxRecDepth 8192 in
theorem r48672 : state 48672 = (5005,114698458) := link 96 r48576 (by decide)
set_option maxRecDepth 8192 in
theorem r48768 : state 48768 = (5014,115136987) := link 96 r48672 (by decide)
set_option maxRecDepth 8192 in
theorem r48864 : state 48864 = (5025,115673966) := link 96 r48768 (by decide)
set_option maxRecDepth 8192 in
theorem r48960 : state 48960 = (5032,116016285) := link 96 r48864 (by decide)
set_option maxRecDepth 8192 in
theorem r49056 : state 49056 = (5042,116506413) := link 96 r48960 (by decide)
set_option maxRecDepth 8192 in
theorem r49152 : state 49152 = (5051,116948332) := link 96 r49056 (by decide)
set_option maxRecDepth 8192 in
theorem r49248 : state 49248 = (5061,117440240) := link 96 r49152 (by decide)
set_option maxRecDepth 8192 in
theorem r49344 : state 49344 = (5070,117883917) := link 96 r49248 (by decide)
set_option maxRecDepth 8192 in
theorem r49440 : state 49440 = (5080,118377899) := link 96 r49344 (by decide)
set_option maxRecDepth 8192 in
theorem r49536 : state 49536 = (5089,118823312) := link 96 r49440 (by decide)
set_option maxRecDepth 8192 in
theorem r49632 : state 49632 = (5097,119219944) := link 96 r49536 (by decide)
set_option maxRecDepth 8192 in
theorem r49728 : state 49728 = (5106,119667031) := link 96 r49632 (by decide)
set_option maxRecDepth 8192 in
theorem r49824 : state 49824 = (5117,120214616) := link 96 r49728 (by decide)
set_option maxRecDepth 8192 in
theorem r49920 : state 49920 = (5124,120563701) := link 96 r49824 (by decide)
set_option maxRecDepth 8192 in
theorem r49958 : state 49958 = (5130,120863325) := link 38 r49920 (by decide)
set_option maxRecDepth 8192 in
theorem r50016 : state 50016 = (5133,121013308) := link 58 r49958 (by decide)
set_option maxRecDepth 8192 in
theorem r50112 : state 50112 = (5145,121614074) := link 96 r50016 (by decide)
set_option maxRecDepth 8192 in
theorem r50208 : state 50208 = (5154,122065419) := link 96 r50112 (by decide)
set_option maxRecDepth 8192 in
theorem r50304 : state 50304 = (5162,122467473) := link 96 r50208 (by decide)
set_option maxRecDepth 8192 in
theorem r50400 : state 50400 = (5172,122970977) := link 96 r50304 (by decide)
set_option maxRecDepth 8192 in
theorem r50496 : state 50496 = (5178,123273589) := link 96 r50400 (by decide)
set_option maxRecDepth 8192 in
theorem r50592 : state 50592 = (5189,123829570) := link 96 r50496 (by decide)
set_option maxRecDepth 8192 in
theorem r50688 : state 50688 = (5196,124184041) := link 96 r50592 (by decide)
set_option maxRecDepth 8192 in
theorem r50784 : state 50784 = (5203,124539282) := link 96 r50688 (by decide)
set_option maxRecDepth 8192 in
theorem r50880 : state 50880 = (5211,124946010) := link 96 r50784 (by decide)
set_option maxRecDepth 8192 in
theorem r50976 : state 50976 = (5220,125404403) := link 96 r50880 (by decide)
set_option maxRecDepth 8192 in
theorem r51072 : state 51072 = (5229,125863698) := link 96 r50976 (by decide)
set_option maxRecDepth 8192 in
theorem r51168 : state 51168 = (5235,126170516) := link 96 r51072 (by decide)
set_option maxRecDepth 8192 in
theorem r51204 : state 51204 = (5240,126426477) := link 36 r51168 (by decide)
set_option maxRecDepth 8192 in
theorem r51264 : state 51264 = (5246,126733923) := link 60 r51204 (by decide)
set_option maxRecDepth 8192 in
theorem r51360 : state 51360 = (5254,127144509) := link 96 r51264 (by decide)
set_option maxRecDepth 8192 in
theorem r51456 : state 51456 = (5265,127710096) := link 96 r51360 (by decide)
set_option maxRecDepth 8192 in
theorem r51552 : state 51552 = (5276,128276619) := link 96 r51456 (by decide)
set_option maxRecDepth 8192 in
theorem r51648 : state 51648 = (5286,128792667) := link 96 r51552 (by decide)
set_option maxRecDepth 8192 in
theorem r51680 : state 51680 = (5289,128947678) := link 32 r51648 (by decide)
set_option maxRecDepth 8192 in
theorem r51744 : state 51744 = (5294,129206205) := link 64 r51680 (by decide)
set_option maxRecDepth 8192 in
theorem r51840 : state 51840 = (5304,129724189) := link 96 r51744 (by decide)
set_option maxRecDepth 8192 in
theorem r51936 : state 51936 = (5313,130191182) := link 96 r51840 (by decide)
set_option maxRecDepth 8192 in
theorem r51972 : state 51972 = (5316,130347043) := link 36 r51936 (by decide)
set_option maxRecDepth 8192 in
theorem r52032 : state 52032 = (5322,130659041) := link 60 r51972 (by decide)
set_option maxRecDepth 8192 in
theorem r52104 : state 52104 = (5328,130971469) := link 72 r52032 (by decide)
set_option maxRecDepth 8192 in
theorem r52128 : state 52128 = (5330,131075717) := link 24 r52104 (by decide)
set_option maxRecDepth 8192 in
theorem r52182 : state 52182 = (5335,131336538) := link 54 r52128 (by decide)
set_option maxRecDepth 8192 in
theorem r52224 : state 52224 = (5339,131545334) := link 42 r52182 (by decide)
set_option maxRecDepth 8192 in
theorem r52238 : state 52238 = (5340,131597571) := link 14 r52224 (by decide)
set_option maxRecDepth 8192 in
theorem r52320 : state 52320 = (5348,132015793) := link 82 r52238 (by decide)
set_option maxRecDepth 8192 in
theorem r52416 : state 52416 = (5355,132382364) := link 96 r52320 (by decide)
set_option maxRecDepth 8192 in
theorem r52512 : state 52512 = (5361,132697208) := link 96 r52416 (by decide)
set_option maxRecDepth 8192 in
theorem r52608 : state 52608 = (5371,133222752) := link 96 r52512 (by decide)
set_option maxRecDepth 8192 in
theorem r52704 : state 52704 = (5379,133643986) := link 96 r52608 (by decide)
set_option maxRecDepth 8192 in
theorem r52800 : state 52800 = (5388,134118643) := link 96 r52704 (by decide)
set_option maxRecDepth 8192 in
theorem r52896 : state 52896 = (5397,134594288) := link 96 r52800 (by decide)
set_option maxRecDepth 8192 in
theorem r52904 : state 52904 = (5399,134700092) := link 8 r52896 (by decide)
set_option maxRecDepth 8192 in
theorem r52992 : state 52992 = (5407,135123740) := link 88 r52904 (by decide)
set_option maxRecDepth 8192 in
theorem r53088 : state 53088 = (5415,135548090) := link 96 r52992 (by decide)
set_option maxRecDepth 8192 in
theorem r53184 : state 53184 = (5426,136132533) := link 96 r53088 (by decide)
set_option maxRecDepth 8192 in
theorem r53280 : state 53280 = (5435,136611638) := link 96 r53184 (by decide)
set_option maxRecDepth 8192 in
theorem r53376 : state 53376 = (5442,136984889) := link 96 r53280 (by decide)
set_option maxRecDepth 8192 in
theorem r53472 : state 53472 = (5451,137465616) := link 96 r53376 (by decide)
set_option maxRecDepth 8192 in
theorem r53568 : state 53568 = (5457,137786732) := link 96 r53472 (by decide)
set_option maxRecDepth 8192 in
theorem r53664 : state 53664 = (5470,138483753) := link 96 r53568 (by decide)
set_option maxRecDepth 8192 in
theorem r53760 : state 53760 = (5477,138859752) := link 96 r53664 (by decide)
set_option maxRecDepth 8192 in
theorem r53856 : state 53856 = (5485,139290188) := link 96 r53760 (by decide)
set_option maxRecDepth 8192 in
theorem r53952 : state 53952 = (5497,139937018) := link 96 r53856 (by decide)
set_option maxRecDepth 8192 in
theorem r54048 : state 54048 = (5504,140315019) := link 96 r53952 (by decide)
set_option maxRecDepth 8192 in
theorem r54144 : state 54144 = (5512,140747795) := link 96 r54048 (by decide)
set_option maxRecDepth 8192 in
theorem r54240 : state 54240 = (5518,141072867) := link 96 r54144 (by decide)
set_option maxRecDepth 8192 in
theorem r54288 : state 54288 = (5522,141289951) := link 48 r54240 (by decide)
set_option maxRecDepth 8192 in
theorem r54336 : state 54336 = (5527,141561528) := link 48 r54288 (by decide)
set_option maxRecDepth 8192 in
theorem r54432 : state 54432 = (5538,142159817) := link 96 r54336 (by decide)
set_option maxRecDepth 8192 in
theorem r54528 : state 54528 = (5548,142704645) := link 96 r54432 (by decide)
set_option maxRecDepth 8192 in
theorem r54624 : state 54624 = (5559,143304976) := link 96 r54528 (by decide)
set_option maxRecDepth 8192 in
theorem r54720 : state 54720 = (5567,143742324) := link 96 r54624 (by decide)
set_option maxRecDepth 8192 in
theorem r54816 : state 54816 = (5575,144180428) := link 96 r54720 (by decide)
set_option maxRecDepth 8192 in
theorem r54912 : state 54912 = (5582,144564475) := link 96 r54816 (by decide)
set_option maxRecDepth 8192 in
theorem r55008 : state 55008 = (5591,145059096) := link 96 r54912 (by decide)
set_option maxRecDepth 8192 in
theorem r55104 : state 55104 = (5600,145554599) := link 96 r55008 (by decide)
set_option maxRecDepth 8192 in
theorem r55200 : state 55200 = (5606,145885433) := link 96 r55104 (by decide)
set_option maxRecDepth 8192 in
theorem r55296 : state 55296 = (5616,146437761) := link 96 r55200 (by decide)
set_option maxRecDepth 8192 in
theorem r55392 : state 55392 = (5625,146935862) := link 96 r55296 (by decide)
set_option maxRecDepth 8192 in
theorem r55488 : state 55488 = (5632,147323965) := link 96 r55392 (by decide)
set_option maxRecDepth 8192 in
theorem r55584 : state 55584 = (5638,147657173) := link 96 r55488 (by decide)
set_option maxRecDepth 8192 in
theorem r55680 : state 55680 = (5650,148324781) := link 96 r55584 (by decide)
set_option maxRecDepth 8192 in
theorem r55776 : state 55776 = (5658,148770495) := link 96 r55680 (by decide)
set_option maxRecDepth 8192 in
theorem r55872 : state 55872 = (5671,149496182) := link 96 r55776 (by decide)
set_option maxRecDepth 8192 in
theorem r55968 : state 55968 = (5681,150055400) := link 96 r55872 (by decide)
set_option maxRecDepth 8192 in
theorem r56064 : state 56064 = (5688,150447529) := link 96 r55968 (by decide)
set_option maxRecDepth 8192 in
theorem r56160 : state 56160 = (5697,150952506) := link 96 r56064 (by decide)
set_option maxRecDepth 8192 in
theorem r56256 : state 56256 = (5706,151458361) := link 96 r56160 (by decide)
set_option maxRecDepth 8192 in
theorem r56352 : state 56352 = (5712,151796103) := link 96 r56256 (by decide)
set_option maxRecDepth 8192 in
theorem r56448 : state 56448 = (5722,152360113) := link 96 r56352 (by decide)
set_option maxRecDepth 8192 in
theorem r56544 : state 56544 = (5736,153151117) := link 96 r56448 (by decide)
set_option maxRecDepth 8192 in
theorem r56640 : state 56640 = (5743,153547346) := link 96 r56544 (by decide)
set_option maxRecDepth 8192 in
theorem r56736 : state 56736 = (5752,154057563) := link 96 r56640 (by decide)
set_option maxRecDepth 8192 in
theorem r56822 : state 56822 = (5762,154625399) := link 86 r56736 (by decide)
set_option maxRecDepth 8192 in
theorem r56832 : state 56832 = (5763,154682226) := link 10 r56822 (by decide)
set_option maxRecDepth 8192 in
theorem r56928 : state 56928 = (5773,155251144) := link 96 r56832 (by decide)
set_option maxRecDepth 8192 in
theorem r57024 : state 57024 = (5782,155763849) := link 96 r56928 (by decide)
set_option maxRecDepth 8192 in
theorem r57120 : state 57120 = (5792,156334595) := link 96 r57024 (by decide)
set_option maxRecDepth 8192 in
theorem r57204 : state 57204 = (5802,156906259) := link 84 r57120 (by decide)
set_option maxRecDepth 8192 in
theorem r57216 : state 57216 = (5802,156906259) := link 12 r57204 (by decide)
set_option maxRecDepth 8192 in
theorem r57312 : state 57312 = (5812,157478865) := link 96 r57216 (by decide)
set_option maxRecDepth 8192 in
theorem r57408 : state 57408 = (5821,157995130) := link 96 r57312 (by decide)
set_option maxRecDepth 8192 in
theorem r57504 : state 57504 = (5828,158397377) := link 96 r57408 (by decide)
set_option maxRecDepth 8192 in
theorem r57600 : state 57600 = (5835,158800300) := link 96 r57504 (by decide)
set_option maxRecDepth 8192 in
theorem r57696 : state 57696 = (5843,159261516) := link 96 r57600 (by decide)
set_option maxRecDepth 8192 in
theorem r57792 : state 57792 = (5855,159954432) := link 96 r57696 (by decide)
set_option maxRecDepth 8192 in
theorem r57888 : state 57888 = (5864,160474945) := link 96 r57792 (by decide)
set_option maxRecDepth 8192 in
theorem r57984 : state 57984 = (5872,160938425) := link 96 r57888 (by decide)
set_option maxRecDepth 8192 in
theorem r58080 : state 58080 = (5882,161518837) := link 96 r57984 (by decide)
set_option maxRecDepth 8192 in
theorem r58176 : state 58176 = (5891,162042076) := link 96 r58080 (by decide)
set_option maxRecDepth 8192 in
theorem r58272 : state 58272 = (5902,162682503) := link 96 r58176 (by decide)
set_option maxRecDepth 8192 in
theorem r58368 : state 58368 = (5908,163032513) := link 96 r58272 (by decide)
set_option maxRecDepth 8192 in
theorem r58464 : state 58464 = (5920,163733487) := link 96 r58368 (by decide)
set_option maxRecDepth 8192 in
theorem r58560 : state 58560 = (5926,164084585) := link 96 r58464 (by decide)
set_option maxRecDepth 8192 in
theorem r58656 : state 58656 = (5933,164494752) := link 96 r58560 (by decide)
set_option maxRecDepth 8192 in
theorem r58752 : state 58752 = (5943,165081740) := link 96 r58656 (by decide)
set_option maxRecDepth 8192 in
theorem r58848 : state 58848 = (5949,165434438) := link 96 r58752 (by decide)
set_option maxRecDepth 8192 in
theorem r58944 : state 58944 = (5958,165964655) := link 96 r58848 (by decide)
set_option maxRecDepth 8192 in
theorem r59040 : state 59040 = (5968,166554645) := link 96 r58944 (by decide)
set_option maxRecDepth 8192 in
theorem r59136 : state 59136 = (5979,167204596) := link 96 r59040 (by decide)
set_option maxRecDepth 8192 in
theorem r59232 : state 59232 = (5989,167796448) := link 96 r59136 (by decide)
set_option maxRecDepth 8192 in
theorem r59328 : state 59328 = (5995,168151980) := link 96 r59232 (by decide)
set_option maxRecDepth 8192 in
theorem r59424 : state 59424 = (6008,168923889) := link 96 r59328 (by decide)
set_option maxRecDepth 8192 in
theorem r59520 : state 59520 = (6018,169518603) := link 96 r59424 (by decide)
set_option maxRecDepth 8192 in
theorem r59616 : state 59616 = (6024,169876019) := link 96 r59520 (by decide)
set_option maxRecDepth 8192 in
theorem r59712 : state 59712 = (6036,170591925) := link 96 r59616 (by decide)
set_option maxRecDepth 8192 in
theorem r59808 : state 59808 = (6045,171129758) := link 96 r59712 (by decide)
set_option maxRecDepth 8192 in
theorem r59904 : state 59904 = (6050,171429029) := link 96 r59808 (by decide)
set_option maxRecDepth 8192 in
theorem r60000 : state 60000 = (6057,171848738) := link 96 r59904 (by decide)
set_option maxRecDepth 8192 in
theorem r60096 : state 60096 = (6066,172389215) := link 96 r60000 (by decide)
set_option maxRecDepth 8192 in
theorem r60192 : state 60192 = (6076,172990571) := link 96 r60096 (by decide)
set_option maxRecDepth 8192 in
theorem r60288 : state 60288 = (6083,173412258) := link 96 r60192 (by decide)
set_option maxRecDepth 8192 in
theorem r60344 : state 60344 = (6089,173774168) := link 56 r60288 (by decide)
set_option maxRecDepth 8192 in
theorem r60384 : state 60384 = (6092,173955277) := link 40 r60344 (by decide)
set_option maxRecDepth 8192 in
theorem r60480 : state 60480 = (6098,174317863) := link 96 r60384 (by decide)
set_option maxRecDepth 8192 in
theorem r60576 : state 60576 = (6104,174680949) := link 96 r60480 (by decide)
set_option maxRecDepth 8192 in
theorem r60672 : state 60672 = (6116,175408481) := link 96 r60576 (by decide)
set_option maxRecDepth 8192 in
theorem r60768 : state 60768 = (6126,176015749) := link 96 r60672 (by decide)
set_option maxRecDepth 8192 in
theorem r60864 : state 60864 = (6132,176380585) := link 96 r60768 (by decide)
set_option maxRecDepth 8192 in
theorem r60960 : state 60960 = (6144,177111535) := link 96 r60864 (by decide)
set_option maxRecDepth 8192 in
theorem r61056 : state 61056 = (6151,177538656) := link 96 r60960 (by decide)
set_option maxRecDepth 8192 in
theorem r61152 : state 61152 = (6158,177966445) := link 96 r61056 (by decide)
set_option maxRecDepth 8192 in
theorem r61248 : state 61248 = (6163,178272432) := link 96 r61152 (by decide)
set_option maxRecDepth 8192 in
theorem r61344 : state 61344 = (6172,178824163) := link 96 r61248 (by decide)
set_option maxRecDepth 8192 in
theorem r61440 : state 61440 = (6179,179253872) := link 96 r61344 (by decide)
set_option maxRecDepth 8192 in
theorem r61536 : state 61536 = (6189,179868716) := link 96 r61440 (by decide)
set_option maxRecDepth 8192 in
theorem r61632 : state 61632 = (6200,180546145) := link 96 r61536 (by decide)
set_option maxRecDepth 8192 in
theorem r61728 : state 61728 = (6211,181224584) := link 96 r61632 (by decide)
set_option maxRecDepth 8192 in
theorem r61824 : state 61824 = (6217,181595234) := link 96 r61728 (by decide)
set_option maxRecDepth 8192 in
theorem r61920 : state 61920 = (6223,181966434) := link 96 r61824 (by decide)
set_option maxRecDepth 8192 in
theorem r61934 : state 61934 = (6225,182090294) := link 14 r61920 (by decide)
set_option maxRecDepth 8192 in
theorem r62016 : state 62016 = (6234,182648123) := link 82 r61934 (by decide)
set_option maxRecDepth 8192 in
theorem r62112 : state 62112 = (6242,183144587) := link 96 r62016 (by decide)
set_option maxRecDepth 8192 in
theorem r62208 : state 62208 = (6253,183828346) := link 96 r62112 (by decide)
set_option maxRecDepth 8192 in
theorem r62304 : state 62304 = (6260,184264183) := link 96 r62208 (by decide)
set_option maxRecDepth 8192 in
theorem r62400 : state 62400 = (6266,184638225) := link 96 r62304 (by decide)
set_option maxRecDepth 8192 in
theorem r62496 : state 62496 = (6274,185137825) := link 96 r62400 (by decide)
set_option maxRecDepth 8192 in
theorem r62592 : state 62592 = (6283,185700686) := link 96 r62496 (by decide)
set_option maxRecDepth 8192 in
theorem r62688 : state 62688 = (6293,186327084) := link 96 r62592 (by decide)
set_option maxRecDepth 8192 in
theorem r62784 : state 62784 = (6300,186766269) := link 96 r62688 (by decide)
set_option maxRecDepth 8192 in
theorem r62880 : state 62880 = (6308,187268961) := link 96 r62784 (by decide)
set_option maxRecDepth 8192 in
theorem r62976 : state 62976 = (6316,187772417) := link 96 r62880 (by decide)
set_option maxRecDepth 8192 in
theorem r63072 : state 63072 = (6324,188276543) := link 96 r62976 (by decide)
set_option maxRecDepth 8192 in
theorem r63168 : state 63168 = (6332,188781415) := link 96 r63072 (by decide)
set_option maxRecDepth 8192 in
theorem r63264 : state 63264 = (6338,189160689) := link 96 r63168 (by decide)
set_option maxRecDepth 8192 in
theorem r63360 : state 63360 = (6348,189793855) := link 96 r63264 (by decide)
set_option maxRecDepth 8192 in
theorem r63456 : state 63456 = (6359,190491268) := link 96 r63360 (by decide)
set_option maxRecDepth 8192 in
theorem r63552 : state 63552 = (6369,191126272) := link 96 r63456 (by decide)
set_option maxRecDepth 8192 in
theorem r63648 : state 63648 = (6380,191825895) := link 96 r63552 (by decide)
set_option maxRecDepth 8192 in
theorem r63720 : state 63720 = (6390,192462749) := link 72 r63648 (by decide)
set_option maxRecDepth 8192 in
theorem r63744 : state 63744 = (6393,192653956) := link 24 r63720 (by decide)
set_option maxRecDepth 8192 in
theorem r63840 : state 63840 = (6402,193228137) := link 96 r63744 (by decide)
set_option maxRecDepth 8192 in
theorem r63936 : state 63936 = (6410,193739201) := link 96 r63840 (by decide)
set_option maxRecDepth 8192 in
theorem r64032 : state 64032 = (6416,194123163) := link 96 r63936 (by decide)
set_option maxRecDepth 8192 in
theorem r64128 : state 64128 = (6424,194635767) := link 96 r64032 (by decide)
set_option maxRecDepth 8192 in
theorem r64224 : state 64224 = (6432,195149215) := link 96 r64128 (by decide)
set_option maxRecDepth 8192 in
theorem r64320 : state 64320 = (6440,195663439) := link 96 r64224 (by decide)
set_option maxRecDepth 8192 in
theorem r64416 : state 64416 = (6446,196049655) := link 96 r64320 (by decide)
set_option maxRecDepth 8192 in
theorem r64512 : state 64512 = (6453,196500902) := link 96 r64416 (by decide)
set_option maxRecDepth 8192 in
theorem r64608 : state 64608 = (6460,196952883) := link 96 r64512 (by decide)
set_option maxRecDepth 8192 in
theorem r64704 : state 64704 = (6470,197599349) := link 96 r64608 (by decide)
set_option maxRecDepth 8192 in
theorem r64800 : state 64800 = (6477,198052642) := link 96 r64704 (by decide)
set_option maxRecDepth 8192 in
theorem r64896 : state 64896 = (6485,198571490) := link 96 r64800 (by decide)
set_option maxRecDepth 8192 in
theorem r64992 : state 64992 = (6492,199026015) := link 96 r64896 (by decide)
set_option maxRecDepth 8192 in
theorem r65088 : state 65088 = (6501,199611302) := link 96 r64992 (by decide)
set_option maxRecDepth 8192 in
theorem r65184 : state 65184 = (6515,200523234) := link 96 r65088 (by decide)
set_option maxRecDepth 8192 in
theorem r65280 : state 65280 = (6521,200914682) := link 96 r65184 (by decide)
set_option maxRecDepth 8192 in
theorem r65376 : state 65376 = (6529,201437302) := link 96 r65280 (by decide)
set_option maxRecDepth 8192 in
theorem r65472 : state 65472 = (6538,202026071) := link 96 r65376 (by decide)
set_option maxRecDepth 8192 in
theorem r65568 : state 65568 = (6548,202681377) := link 96 r65472 (by decide)
set_option maxRecDepth 8192 in
theorem r65664 : state 65664 = (6559,203403166) := link 96 r65568 (by decide)
set_option maxRecDepth 8192 in
theorem r65760 : state 65760 = (6569,204060246) := link 96 r65664 (by decide)
set_option maxRecDepth 8192 in
theorem r65856 : state 65856 = (6579,204718410) := link 96 r65760 (by decide)
set_option maxRecDepth 8192 in
theorem r65952 : state 65952 = (6586,205179785) := link 96 r65856 (by decide)
set_option maxRecDepth 8192 in
theorem r66048 : state 66048 = (6595,205773816) := link 96 r65952 (by decide)
set_option maxRecDepth 8192 in
theorem r66144 : state 66144 = (6603,206302582) := link 96 r66048 (by decide)
set_option maxRecDepth 8192 in
theorem r66240 : state 66240 = (6610,206765915) := link 96 r66144 (by decide)
set_option maxRecDepth 8192 in
theorem r66336 : state 66336 = (6613,206964780) := link 96 r66240 (by decide)
set_option maxRecDepth 8192 in
theorem r66432 : state 66432 = (6624,207694907) := link 96 r66336 (by decide)
set_option maxRecDepth 8192 in
theorem r66528 : state 66528 = (6632,208226765) := link 96 r66432 (by decide)
set_option maxRecDepth 8192 in
theorem r66624 : state 66624 = (6642,208892459) := link 96 r66528 (by decide)
set_option maxRecDepth 8192 in
theorem r66720 : state 66720 = (6649,209359178) := link 96 r66624 (by decide)
set_option maxRecDepth 8192 in
theorem r66816 : state 66816 = (6658,209960031) := link 96 r66720 (by decide)
set_option maxRecDepth 8192 in
theorem r66912 : state 66912 = (6666,210494909) := link 96 r66816 (by decide)
set_option maxRecDepth 8192 in
theorem r67008 : state 67008 = (6676,211164433) := link 96 r66912 (by decide)
set_option maxRecDepth 8192 in
theorem r67104 : state 67104 = (6685,211767952) := link 96 r67008 (by decide)
set_option maxRecDepth 8192 in
theorem r67200 : state 67200 = (6695,212439518) := link 96 r67104 (by decide)
set_option maxRecDepth 8192 in
theorem r67296 : state 67296 = (6705,213111950) := link 96 r67200 (by decide)
set_option maxRecDepth 8192 in
theorem r67392 : state 67392 = (6711,213516048) := link 96 r67296 (by decide)
set_option maxRecDepth 8192 in
theorem r67488 : state 67488 = (6722,214257835) := link 96 r67392 (by decide)
set_option maxRecDepth 8192 in
theorem r67584 : state 67584 = (6734,215068247) := link 96 r67488 (by decide)
set_option maxRecDepth 8192 in
theorem r67680 : state 67680 = (6741,215541624) := link 96 r67584 (by decide)
set_option maxRecDepth 8192 in
theorem r67776 : state 67776 = (6750,216151259) := link 96 r67680 (by decide)
set_option maxRecDepth 8192 in
theorem r67872 : state 67872 = (6760,216829427) := link 96 r67776 (by decide)
set_option maxRecDepth 8192 in
theorem r67968 : state 67968 = (6771,217576660) := link 96 r67872 (by decide)
set_option maxRecDepth 8192 in
theorem r68064 : state 68064 = (6778,218052795) := link 96 r67968 (by decide)
set_option maxRecDepth 8192 in
theorem r68160 : state 68160 = (6785,218529564) := link 96 r68064 (by decide)
set_option maxRecDepth 8192 in
theorem r68210 : state 68210 = (6789,218802312) := link 50 r68160 (by decide)
set_option maxRecDepth 8192 in
theorem r68256 : state 68256 = (6793,219075210) := link 46 r68210 (by decide)
set_option maxRecDepth 8192 in
theorem r68352 : state 68352 = (6799,219485022) := link 96 r68256 (by decide)
set_option maxRecDepth 8192 in
theorem r68448 : state 68448 = (6805,219895508) := link 96 r68352 (by decide)
set_option maxRecDepth 8192 in
theorem r68544 : state 68544 = (6817,220717512) := link 96 r68448 (by decide)
set_option maxRecDepth 8192 in
theorem r68640 : state 68640 = (6823,221129140) := link 96 r68544 (by decide)
set_option maxRecDepth 8192 in
theorem r68736 : state 68736 = (6831,221678690) := link 96 r68640 (by decide)
set_option maxRecDepth 8192 in
theorem r68814 : state 68814 = (6839,222228838) := link 78 r68736 (by decide)
set_option maxRecDepth 8192 in
theorem r68832 : state 68832 = (6841,222366478) := link 18 r68814 (by decide)
set_option maxRecDepth 8192 in
theorem r68928 : state 68928 = (6851,223055444) := link 96 r68832 (by decide)
set_option maxRecDepth 8192 in
theorem r69024 : state 69024 = (6857,223469378) := link 96 r68928 (by decide)
set_option maxRecDepth 8192 in
theorem r69120 : state 69120 = (6864,223952867) := link 96 r69024 (by decide)
set_option maxRecDepth 8192 in
theorem r69216 : state 69216 = (6873,224575384) := link 96 r69120 (by decide)
set_option maxRecDepth 8192 in
theorem r69312 : state 69312 = (6880,225060103) := link 96 r69216 (by decide)
set_option maxRecDepth 8192 in
theorem r69408 : state 69408 = (6890,225753737) := link 96 r69312 (by decide)
set_option maxRecDepth 8192 in
theorem r69504 : state 69504 = (6902,226587355) := link 96 r69408 (by decide)
set_option maxRecDepth 8192 in
theorem r69600 : state 69600 = (6905,226796044) := link 96 r69504 (by decide)
set_option maxRecDepth 8192 in
theorem r69696 : state 69696 = (6910,227144349) := link 96 r69600 (by decide)
set_option maxRecDepth 8192 in
theorem r69792 : state 69792 = (6918,227702301) := link 96 r69696 (by decide)
set_option maxRecDepth 8192 in
theorem r69888 : state 69888 = (6927,228330860) := link 96 r69792 (by decide)
set_option maxRecDepth 8192 in
theorem r69984 : state 69984 = (6933,228750430) := link 96 r69888 (by decide)
set_option maxRecDepth 8192 in
theorem r70080 : state 70080 = (6944,229520747) := link 96 r69984 (by decide)
set_option maxRecDepth 8192 in
theorem r70176 : state 70176 = (6953,230151918) := link 96 r70080 (by decide)
set_option maxRecDepth 8192 in
theorem r70272 : state 70272 = (6965,230994516) := link 96 r70176 (by decide)
set_option maxRecDepth 8192 in
theorem r70368 : state 70368 = (6972,231486723) := link 96 r70272 (by decide)
set_option maxRecDepth 8192 in
theorem r70464 : state 70464 = (6982,232190907) := link 96 r70368 (by decide)
set_option maxRecDepth 8192 in
theorem r70560 : state 70560 = (6990,232754987) := link 96 r70464 (by decide)
set_option maxRecDepth 8192 in
theorem r70656 : state 70656 = (6999,233390416) := link 96 r70560 (by decide)
set_option maxRecDepth 8192 in
theorem r70752 : state 70752 = (7006,233885245) := link 96 r70656 (by decide)
set_option maxRecDepth 8192 in
theorem r70848 : state 70848 = (7013,234380850) := link 96 r70752 (by decide)
set_option maxRecDepth 8192 in
theorem r70944 : state 70944 = (7024,235160657) := link 96 r70848 (by decide)
set_option maxRecDepth 8192 in
theorem r71040 : state 71040 = (7036,236012503) := link 96 r70944 (by decide)
set_option maxRecDepth 8192 in
theorem r71136 : state 71136 = (7042,236439049) := link 96 r71040 (by decide)
set_option maxRecDepth 8192 in
theorem r71232 : state 71232 = (7050,237008391) := link 96 r71136 (by decide)
set_option maxRecDepth 8192 in
theorem r71318 : state 71318 = (7059,237649788) := link 86 r71232 (by decide)
set_option maxRecDepth 8192 in
theorem r71328 : state 71328 = (7060,237721115) := link 10 r71318 (by decide)
set_option maxRecDepth 8192 in
theorem r71424 : state 71424 = (7074,238720297) := link 96 r71328 (by decide)
set_option maxRecDepth 8192 in
theorem r71520 : state 71520 = (7083,239363468) := link 96 r71424 (by decide)
set_option maxRecDepth 8192 in
theorem r71616 : state 71616 = (7091,239935954) := link 96 r71520 (by decide)
set_option maxRecDepth 8192 in
theorem r71712 : state 71712 = (7099,240509378) := link 96 r71616 (by decide)
set_option maxRecDepth 8192 in
theorem r71808 : state 71808 = (7106,241011685) := link 96 r71712 (by decide)
set_option maxRecDepth 8192 in
theorem r71904 : state 71904 = (7117,241802118) := link 96 r71808 (by decide)
set_option maxRecDepth 8192 in
theorem r72000 : state 72000 = (7128,242593661) := link 96 r71904 (by decide)
set_option maxRecDepth 8192 in
theorem r72096 : state 72096 = (7137,243242184) := link 96 r72000 (by decide)
set_option maxRecDepth 8192 in
theorem r72192 : state 72192 = (7145,243819306) := link 96 r72096 (by decide)
set_option maxRecDepth 8192 in
theorem r72288 : state 72288 = (7156,244614025) := link 96 r72192 (by decide)
set_option maxRecDepth 8192 in
theorem r72384 : state 72384 = (7164,245192805) := link 96 r72288 (by decide)
set_option maxRecDepth 8192 in
theorem r72480 : state 72480 = (7169,245555054) := link 96 r72384 (by decide)
set_option maxRecDepth 8192 in
theorem r72576 : state 72576 = (7177,246135218) := link 96 r72480 (by decide)
set_option maxRecDepth 8192 in
theorem r72672 : state 72672 = (7186,246788919) := link 96 r72576 (by decide)
set_option maxRecDepth 8192 in
theorem r72768 : state 72768 = (7197,247588816) := link 96 r72672 (by decide)
set_option maxRecDepth 8192 in
theorem r72864 : state 72864 = (7201,247880112) := link 96 r72768 (by decide)
set_option maxRecDepth 8192 in
theorem r72960 : state 72960 = (7215,248900888) := link 96 r72864 (by decide)
set_option maxRecDepth 8192 in
theorem r73056 : state 73056 = (7224,249557995) := link 96 r72960 (by decide)
set_option maxRecDepth 8192 in
theorem r73152 : state 73152 = (7232,250142811) := link 96 r73056 (by decide)
set_option maxRecDepth 8192 in
theorem r73248 : state 73248 = (7236,250435661) := link 96 r73152 (by decide)
set_option maxRecDepth 8192 in
theorem r73310 : state 73310 = (7241,250802100) := link 62 r73248 (by decide)
set_option maxRecDepth 8192 in
theorem r73344 : state 73344 = (7243,250948758) := link 34 r73310 (by decide)
set_option maxRecDepth 8192 in
theorem r73440 : state 73440 = (7252,251609239) := link 96 r73344 (by decide)
set_option maxRecDepth 8192 in
theorem r73536 : state 73536 = (7260,252197151) := link 96 r73440 (by decide)
set_option maxRecDepth 8192 in
theorem r73632 : state 73632 = (7270,252932981) := link 96 r73536 (by decide)
set_option maxRecDepth 8192 in
theorem r73728 : state 73728 = (7281,253743494) := link 96 r73632 (by decide)
set_option maxRecDepth 8192 in
theorem r73824 : state 73824 = (7287,254186198) := link 96 r73728 (by decide)
set_option maxRecDepth 8192 in
theorem r73920 : state 73920 = (7295,254777184) := link 96 r73824 (by decide)
set_option maxRecDepth 8192 in
theorem r74016 : state 74016 = (7301,255220950) := link 96 r73920 (by decide)
set_option maxRecDepth 8192 in
theorem r74112 : state 74112 = (7311,255961554) := link 96 r74016 (by decide)
set_option maxRecDepth 8192 in
theorem r74208 : state 74208 = (7322,256777431) := link 96 r74112 (by decide)
set_option maxRecDepth 8192 in
theorem r74304 : state 74304 = (7330,257371503) := link 96 r74208 (by decide)
set_option maxRecDepth 8192 in
theorem r74400 : state 74400 = (7339,258040668) := link 96 r74304 (by decide)
set_option maxRecDepth 8192 in
theorem r74496 : state 74496 = (7347,258636214) := link 96 r74400 (by decide)
set_option maxRecDepth 8192 in
theorem r74592 : state 74592 = (7357,259381648) := link 96 r74496 (by decide)
set_option maxRecDepth 8192 in
theorem r74688 : state 74688 = (7363,259829428) := link 96 r74592 (by decide)
set_option maxRecDepth 8192 in
theorem r74784 : state 74784 = (7375,260726260) := link 96 r74688 (by decide)
set_option maxRecDepth 8192 in
theorem r74880 : state 74880 = (7384,261399839) := link 96 r74784 (by decide)
set_option maxRecDepth 8192 in
theorem r74976 : state 74976 = (7393,262074102) := link 96 r74880 (by decide)
set_option maxRecDepth 8192 in
theorem r75072 : state 75072 = (7399,262524250) := link 96 r74976 (by decide)
set_option maxRecDepth 8192 in
theorem r75168 : state 75168 = (7406,263050131) := link 96 r75072 (by decide)
set_option maxRecDepth 8192 in
theorem r75264 : state 75264 = (7416,263802253) := link 96 r75168 (by decide)
set_option maxRecDepth 8192 in
theorem r75360 : state 75360 = (7425,264480084) := link 96 r75264 (by decide)
set_option maxRecDepth 8192 in
theorem r75456 : state 75456 = (7434,265158687) := link 96 r75360 (by decide)
set_option maxRecDepth 8192 in
theorem r75552 : state 75552 = (7442,265762841) := link 96 r75456 (by decide)
set_option maxRecDepth 8192 in
theorem r75648 : state 75648 = (7452,266518799) := link 96 r75552 (by decide)
set_option maxRecDepth 8192 in
theorem r75744 : state 75744 = (7463,267351476) := link 96 r75648 (by decide)
set_option maxRecDepth 8192 in
theorem r75840 : state 75840 = (7471,267957828) := link 96 r75744 (by decide)
set_option maxRecDepth 8192 in
theorem r75936 : state 75936 = (7476,268337277) := link 96 r75840 (by decide)
set_option maxRecDepth 8192 in
theorem r76032 : state 76032 = (7487,269173096) := link 96 r75936 (by decide)
set_option maxRecDepth 8192 in
theorem r76128 : state 76128 = (7494,269705711) := link 96 r76032 (by decide)
set_option maxRecDepth 8192 in
theorem r76224 : state 76224 = (7501,270238886) := link 96 r76128 (by decide)
set_option maxRecDepth 8192 in
theorem r76320 : state 76320 = (7510,270925257) := link 96 r76224 (by decide)
set_option maxRecDepth 8192 in
theorem r76416 : state 76416 = (7517,271459838) := link 96 r76320 (by decide)
set_option maxRecDepth 8192 in
theorem r76512 : state 76512 = (7527,272224536) := link 96 r76416 (by decide)
set_option maxRecDepth 8192 in
theorem r76608 : state 76608 = (7536,272913623) := link 96 r76512 (by decide)
set_option maxRecDepth 8192 in
theorem r76704 : state 76704 = (7543,273450270) := link 96 r76608 (by decide)
set_option maxRecDepth 8192 in
theorem r76800 : state 76800 = (7550,273987559) := link 96 r76704 (by decide)
set_option maxRecDepth 8192 in
theorem r76896 : state 76896 = (7559,274679150) := link 96 r76800 (by decide)
set_option maxRecDepth 8192 in
theorem r76992 : state 76992 = (7567,275294696) := link 96 r76896 (by decide)
set_option maxRecDepth 8192 in
theorem r77088 : state 77088 = (7575,275911006) := link 96 r76992 (by decide)
set_option maxRecDepth 8192 in
theorem r77184 : state 77184 = (7582,276450969) := link 96 r77088 (by decide)
set_option maxRecDepth 8192 in
theorem r77238 : state 77238 = (7586,276759811) := link 54 r77184 (by decide)
set_option maxRecDepth 8192 in
theorem r77280 : state 77280 = (7594,277377881) := link 42 r77238 (by decide)
set_option maxRecDepth 8192 in
theorem r77376 : state 77376 = (7602,277996577) := link 96 r77280 (by decide)
set_option maxRecDepth 8192 in
theorem r77472 : state 77472 = (7609,278538522) := link 96 r77376 (by decide)
set_option maxRecDepth 8192 in
theorem r77568 : state 77568 = (7622,279546291) := link 96 r77472 (by decide)
set_option maxRecDepth 8192 in
theorem r77664 : state 77664 = (7632,280322407) := link 96 r77568 (by decide)
set_option maxRecDepth 8192 in
theorem r77760 : state 77760 = (7643,281177250) := link 96 r77664 (by decide)
set_option maxRecDepth 8192 in
theorem r77856 : state 77856 = (7651,281799666) := link 96 r77760 (by decide)
set_option maxRecDepth 8192 in
theorem r77952 : state 77952 = (7658,282345001) := link 96 r77856 (by decide)
set_option maxRecDepth 8192 in
theorem r78048 : state 78048 = (7666,282969025) := link 96 r77952 (by decide)
set_option maxRecDepth 8192 in
theorem r78144 : state 78144 = (7673,283515710) := link 96 r78048 (by decide)
set_option maxRecDepth 8192 in
theorem r78240 : state 78240 = (7683,284297598) := link 96 r78144 (by decide)
set_option maxRecDepth 8192 in
theorem r78336 : state 78336 = (7691,284923894) := link 96 r78240 (by decide)
set_option maxRecDepth 8192 in
theorem r78432 : state 78432 = (7696,285315777) := link 96 r78336 (by decide)
set_option maxRecDepth 8192 in
theorem r78528 : state 78528 = (7705,286022120) := link 96 r78432 (by decide)
set_option maxRecDepth 8192 in
theorem r78624 : state 78624 = (7715,286807876) := link 96 r78528 (by decide)
set_option maxRecDepth 8192 in
theorem r78720 : state 78720 = (7722,287358629) := link 96 r78624 (by decide)
set_option maxRecDepth 8192 in
theorem r78816 : state 78816 = (7731,288067634) := link 96 r78720 (by decide)
set_option maxRecDepth 8192 in
theorem r78912 : state 78912 = (7740,288777453) := link 96 r78816 (by decide)
set_option maxRecDepth 8192 in
theorem r79008 : state 79008 = (7746,289251187) := link 96 r78912 (by decide)
set_option maxRecDepth 8192 in
theorem r79104 : state 79104 = (7752,289725553) := link 96 r79008 (by decide)
set_option maxRecDepth 8192 in
theorem r79140 : state 79140 = (7755,289962936) := link 36 r79104 (by decide)
set_option maxRecDepth 8192 in
theorem r79200 : state 79200 = (7762,290517107) := link 60 r79140 (by decide)
set_option maxRecDepth 8192 in
theorem r79296 : state 79296 = (7770,291151103) := link 96 r79200 (by decide)
set_option maxRecDepth 8192 in
theorem r79392 : state 79392 = (7779,291865154) := link 96 r79296 (by decide)
set_option maxRecDepth 8192 in
theorem r79488 : state 79488 = (7788,292579969) := link 96 r79392 (by decide)
set_option maxRecDepth 8192 in
theorem r79584 : state 79584 = (7795,293136778) := link 96 r79488 (by decide)
set_option maxRecDepth 8192 in
theorem r79680 : state 79680 = (7805,293933028) := link 96 r79584 (by decide)
set_option maxRecDepth 8192 in
theorem r79776 : state 79776 = (7812,294491021) := link 96 r79680 (by decide)
set_option maxRecDepth 8192 in
theorem r79872 : state 79872 = (7824,295448951) := link 96 r79776 (by decide)
set_option maxRecDepth 8192 in
theorem r79968 : state 79968 = (7832,296088273) := link 96 r79872 (by decide)
set_option maxRecDepth 8192 in
theorem r80064 : state 80064 = (7840,296728319) := link 96 r79968 (by decide)
set_option maxRecDepth 8192 in
theorem r80160 : state 80160 = (7848,297369275) := link 96 r80064 (by decide)
set_option maxRecDepth 8192 in
theorem r80256 : state 80256 = (7859,298251574) := link 96 r80160 (by decide)
set_option maxRecDepth 8192 in
theorem r80352 : state 80352 = (7868,298974319) := link 96 r80256 (by decide)
set_option maxRecDepth 8192 in
theorem r80448 : state 80448 = (7874,299456721) := link 96 r80352 (by decide)
set_option maxRecDepth 8192 in
theorem r80544 : state 80544 = (7882,300100671) := link 96 r80448 (by decide)
set_option maxRecDepth 8192 in
theorem r80640 : state 80640 = (7890,300745485) := link 96 r80544 (by decide)
set_option maxRecDepth 8192 in
theorem r80736 : state 80736 = (7900,301552275) := link 96 r80640 (by decide)
set_option maxRecDepth 8192 in
theorem r80832 : state 80832 = (7912,302521659) := link 96 r80736 (by decide)
set_option maxRecDepth 8192 in
theorem r80928 : state 80928 = (7920,303168761) := link 96 r80832 (by decide)
set_option maxRecDepth 8192 in
theorem r81024 : state 81024 = (7930,303978601) := link 96 r80928 (by decide)
set_option maxRecDepth 8192 in
theorem r81084 : state 81084 = (7938,304627043) := link 60 r81024 (by decide)
set_option maxRecDepth 8192 in
theorem r81120 : state 81120 = (7941,304870360) := link 36 r81084 (by decide)
set_option maxRecDepth 8192 in
theorem r81216 : state 81216 = (7949,305519764) := link 96 r81120 (by decide)
set_option maxRecDepth 8192 in
theorem r81312 : state 81312 = (7957,306169922) := link 96 r81216 (by decide)
set_option maxRecDepth 8192 in
theorem r81408 : state 81408 = (7965,306820802) := link 96 r81312 (by decide)
set_option maxRecDepth 8192 in
theorem r81504 : state 81504 = (7970,307227991) := link 96 r81408 (by decide)
set_option maxRecDepth 8192 in
theorem r81600 : state 81600 = (7980,308043419) := link 96 r81504 (by decide)
set_option maxRecDepth 8192 in
theorem r81696 : state 81696 = (7990,308859915) := link 96 r81600 (by decide)
set_option maxRecDepth 8192 in
theorem r81792 : state 81792 = (7999,309595542) := link 96 r81696 (by decide)
set_option maxRecDepth 8192 in
theorem r81888 : state 81888 = (8006,310168449) := link 96 r81792 (by decide)
set_option maxRecDepth 8192 in
theorem r81984 : state 81984 = (8017,311069772) := link 96 r81888 (by decide)
set_option maxRecDepth 8192 in
theorem r82080 : state 82080 = (8028,311972123) := link 96 r81984 (by decide)
set_option maxRecDepth 8192 in
theorem r82176 : state 82176 = (8034,312465019) := link 96 r82080 (by decide)
set_option maxRecDepth 8192 in
theorem r82272 : state 82272 = (8046,313451687) := link 96 r82176 (by decide)
set_option maxRecDepth 8192 in
theorem r82368 : state 82368 = (8053,314027974) := link 96 r82272 (by decide)
set_option maxRecDepth 8192 in
theorem r82464 : state 82464 = (8059,314522468) := link 96 r82368 (by decide)
set_option maxRecDepth 8192 in
theorem r82560 : state 82560 = (8070,315430045) := link 96 r82464 (by decide)
set_option maxRecDepth 8192 in
theorem r82656 : state 82656 = (8080,316256061) := link 96 r82560 (by decide)
set_option maxRecDepth 8192 in
theorem r82752 : state 82752 = (8086,316752317) := link 96 r82656 (by decide)
set_option maxRecDepth 8192 in
theorem r82848 : state 82848 = (8097,317663064) := link 96 r82752 (by decide)
set_option maxRecDepth 8192 in
theorem r82944 : state 82944 = (8103,318160482) := link 96 r82848 (by decide)
set_option maxRecDepth 8192 in
theorem r83040 : state 83040 = (8109,318658458) := link 96 r82944 (by decide)
set_option maxRecDepth 8192 in
theorem r83136 : state 83136 = (8118,319406175) := link 96 r83040 (by decide)
set_option maxRecDepth 8192 in
theorem r83232 : state 83232 = (8126,320071797) := link 96 r83136 (by decide)
set_option maxRecDepth 8192 in
theorem r83328 : state 83328 = (8134,320737949) := link 96 r83232 (by decide)
set_option maxRecDepth 8192 in
theorem r83424 : state 83424 = (8144,321571805) := link 96 r83328 (by decide)
set_option maxRecDepth 8192 in
theorem r83520 : state 83520 = (8152,322239469) := link 96 r83424 (by decide)
set_option maxRecDepth 8192 in
theorem r83616 : state 83616 = (8160,322908063) := link 96 r83520 (by decide)
set_option maxRecDepth 8192 in
theorem r83712 : state 83712 = (8168,323577287) := link 96 r83616 (by decide)
set_option maxRecDepth 8192 in
theorem r83808 : state 83808 = (8175,324163562) := link 96 r83712 (by decide)
set_option maxRecDepth 8192 in
theorem r83904 : state 83904 = (8183,324834444) := link 96 r83808 (by decide)
set_option maxRecDepth 8192 in
theorem r84000 : state 84000 = (8190,325422087) := link 96 r83904 (by decide)
set_option maxRecDepth 8192 in
theorem r84096 : state 84096 = (8198,326094491) := link 96 r84000 (by decide)
set_option maxRecDepth 8192 in
theorem r84192 : state 84192 = (8207,326851864) := link 96 r84096 (by decide)
set_option maxRecDepth 8192 in
theorem r84288 : state 84288 = (8215,327525696) := link 96 r84192 (by decide)
set_option maxRecDepth 8192 in
theorem r84384 : state 84384 = (8223,328200324) := link 96 r84288 (by decide)
set_option maxRecDepth 8192 in
theorem r84480 : state 84480 = (8235,329213480) := link 96 r84384 (by decide)
set_option maxRecDepth 8192 in
theorem r84576 : state 84576 = (8244,329974159) := link 96 r84480 (by decide)
set_option maxRecDepth 8192 in
theorem r84672 : state 84672 = (8250,330481969) := link 96 r84576 (by decide)
set_option maxRecDepth 8192 in
theorem r84768 : state 84768 = (8260,331329143) := link 96 r84672 (by decide)
set_option maxRecDepth 8192 in
theorem r84864 : state 84864 = (8267,331922886) := link 96 r84768 (by decide)
set_option maxRecDepth 8192 in
theorem r84960 : state 84960 = (8272,332347405) := link 96 r84864 (by decide)
set_option maxRecDepth 8192 in
theorem r85056 : state 85056 = (8282,333197423) := link 96 r84960 (by decide)
set_option maxRecDepth 8192 in
theorem r85152 : state 85152 = (8292,334048449) := link 96 r85056 (by decide)
set_option maxRecDepth 8192 in
theorem r85248 : state 85248 = (8302,334900593) := link 96 r85152 (by decide)
set_option maxRecDepth 8192 in
theorem r85344 : state 85344 = (8308,335412429) := link 96 r85248 (by decide)
set_option maxRecDepth 8192 in
theorem r85440 : state 85440 = (8316,336095609) := link 96 r85344 (by decide)
set_option maxRecDepth 8192 in
theorem r85536 : state 85536 = (8325,336865000) := link 96 r85440 (by decide)
set_option maxRecDepth 8192 in
theorem r85632 : state 85632 = (8334,337635369) := link 96 r85536 (by decide)
set_option maxRecDepth 8192 in
theorem r85728 : state 85728 = (8343,338406470) := link 96 r85632 (by decide)
set_option maxRecDepth 8192 in
theorem r85824 : state 85824 = (8349,338921164) := link 96 r85728 (by decide)
set_option maxRecDepth 8192 in
theorem r85920 : state 85920 = (8358,339693905) := link 96 r85824 (by decide)
set_option maxRecDepth 8192 in
theorem r86016 : state 86016 = (8363,340123770) := link 96 r85920 (by decide)
set_option maxRecDepth 8192 in
theorem r86112 : state 86112 = (8370,340726183) := link 96 r86016 (by decide)
set_option maxRecDepth 8192 in
theorem r86162 : state 86162 = (8376,341242985) := link 50 r86112 (by decide)
set_option maxRecDepth 8192 in
theorem r86208 : state 86208 = (8381,341673916) := link 46 r86162 (by decide)
set_option maxRecDepth 8192 in
theorem r86304 : state 86304 = (8392,342622813) := link 96 r86208 (by decide)
set_option maxRecDepth 8192 in
theorem r86400 : state 86400 = (8403,343572758) := link 96 r86304 (by decide)
set_option maxRecDepth 8192 in
theorem r86496 : state 86496 = (8411,344264384) := link 96 r86400 (by decide)
set_option maxRecDepth 8192 in
theorem r86592 : state 86592 = (8420,345043297) := link 96 r86496 (by decide)
set_option maxRecDepth 8192 in
theorem r86688 : state 86688 = (8424,345389829) := link 96 r86592 (by decide)
set_option maxRecDepth 8192 in
theorem r86784 : state 86784 = (8434,346257187) := link 96 r86688 (by decide)
set_option maxRecDepth 8192 in
theorem r86880 : state 86880 = (8441,346865118) := link 96 r86784 (by decide)
set_option maxRecDepth 8192 in
theorem r86976 : state 86976 = (8448,347473715) := link 96 r86880 (by decide)
set_option maxRecDepth 8192 in
theorem r87072 : state 87072 = (8456,348169911) := link 96 r86976 (by decide)
set_option maxRecDepth 8192 in
theorem r87168 : state 87168 = (8464,348866877) := link 96 r87072 (by decide)
set_option maxRecDepth 8192 in
theorem r87264 : state 87264 = (8473,349651840) := link 96 r87168 (by decide)
set_option maxRecDepth 8192 in
theorem r87360 : state 87360 = (8482,350437639) := link 96 r87264 (by decide)
set_option maxRecDepth 8192 in
theorem r87456 : state 87456 = (8489,351049556) := link 96 r87360 (by decide)
set_option maxRecDepth 8192 in
theorem r87552 : state 87552 = (8499,351924688) := link 96 r87456 (by decide)
set_option maxRecDepth 8192 in
theorem r87648 : state 87648 = (8511,352975896) := link 96 r87552 (by decide)
set_option maxRecDepth 8192 in
theorem r87744 : state 87744 = (8522,353940589) := link 96 r87648 (by decide)
set_option maxRecDepth 8192 in
theorem r87840 : state 87840 = (8529,354555144) := link 96 r87744 (by decide)
set_option maxRecDepth 8192 in
theorem r87936 : state 87936 = (8537,355258270) := link 96 r87840 (by decide)
set_option maxRecDepth 8192 in
theorem r88032 : state 88032 = (8547,356138104) := link 96 r87936 (by decide)
set_option maxRecDepth 8192 in
theorem r88128 : state 88128 = (8552,356578499) := link 96 r88032 (by decide)
set_option maxRecDepth 8192 in
theorem r88212 : state 88212 = (8556,356931185) := link 84 r88128 (by decide)
set_option maxRecDepth 8192 in
theorem r88224 : state 88224 = (8557,357019408) := link 12 r88212 (by decide)
set_option maxRecDepth 8192 in
theorem r88320 : state 88320 = (8563,357548996) := link 96 r88224 (by decide)
set_option maxRecDepth 8192 in
theorem r88416 : state 88416 = (8570,358167507) := link 96 r88320 (by decide)
set_option maxRecDepth 8192 in
theorem r88512 : state 88512 = (8577,358786752) := link 96 r88416 (by decide)
set_option maxRecDepth 8192 in
theorem r88608 : state 88608 = (8583,359318122) := link 96 r88512 (by decide)
set_option maxRecDepth 8192 in
theorem r88704 : state 88704 = (8591,360027354) := link 96 r88608 (by decide)
set_option maxRecDepth 8192 in
theorem r88800 : state 88800 = (8599,360737444) := link 96 r88704 (by decide)
set_option maxRecDepth 8192 in
theorem r88896 : state 88896 = (8611,361803492) := link 96 r88800 (by decide)
set_option maxRecDepth 8192 in
theorem r88992 : state 88992 = (8617,362337068) := link 96 r88896 (by decide)
set_option maxRecDepth 8192 in
theorem r89088 : state 89088 = (8630,363494567) := link 96 r88992 (by decide)
set_option maxRecDepth 8192 in
theorem r89184 : state 89184 = (8637,364118420) := link 96 r89088 (by decide)
set_option maxRecDepth 8192 in
theorem r89280 : state 89280 = (8647,365010732) := link 96 r89184 (by decide)
set_option maxRecDepth 8192 in
theorem r89376 : state 89376 = (8653,365546708) := link 96 r89280 (by decide)
set_option maxRecDepth 8192 in
theorem r89472 : state 89472 = (8663,366440880) := link 96 r89376 (by decide)
set_option maxRecDepth 8192 in
theorem r89568 : state 89568 = (8674,367425653) := link 96 r89472 (by decide)
set_option maxRecDepth 8192 in
theorem r89664 : state 89664 = (8684,368321883) := link 96 r89568 (by decide)
set_option maxRecDepth 8192 in
theorem r89760 : state 89760 = (8690,368860105) := link 96 r89664 (by decide)
set_option maxRecDepth 8192 in
theorem r89856 : state 89856 = (8700,369758201) := link 96 r89760 (by decide)
set_option maxRecDepth 8192 in
theorem r89952 : state 89952 = (8708,370477443) := link 96 r89856 (by decide)
set_option maxRecDepth 8192 in
theorem r90048 : state 90048 = (8720,371557423) := link 96 r89952 (by decide)
set_option maxRecDepth 8192 in
theorem r90144 : state 90144 = (8729,372368190) := link 96 r90048 (by decide)
set_option maxRecDepth 8192 in
theorem r90240 : state 90240 = (8740,373360335) := link 96 r90144 (by decide)
set_option maxRecDepth 8192 in
theorem r90336 : state 90336 = (8746,373901999) := link 96 r90240 (by decide)
set_option maxRecDepth 8192 in
theorem r90432 : state 90432 = (8755,374715442) := link 96 r90336 (by decide)
set_option maxRecDepth 8192 in
theorem r90528 : state 90528 = (8764,375529801) := link 96 r90432 (by decide)
set_option maxRecDepth 8192 in
theorem r90624 : state 90624 = (8771,376163828) := link 96 r90528 (by decide)
set_option maxRecDepth 8192 in
theorem r90720 : state 90720 = (8780,376979871) := link 96 r90624 (by decide)
set_option maxRecDepth 8192 in
theorem r90816 : state 90816 = (8785,377433734) := link 96 r90720 (by decide)
set_option maxRecDepth 8192 in
theorem r90912 : state 90912 = (8795,378342368) := link 96 r90816 (by decide)
set_option maxRecDepth 8192 in
theorem r91008 : state 91008 = (8802,378979097) := link 96 r90912 (by decide)
set_option maxRecDepth 8192 in
theorem r91104 : state 91104 = (8809,379616514) := link 96 r91008 (by decide)
set_option maxRecDepth 8192 in
theorem r91200 : state 91200 = (8821,380710372) := link 96 r91104 (by decide)
set_option maxRecDepth 8192 in
theorem r91296 : state 91296 = (8828,381349157) := link 96 r91200 (by decide)
set_option maxRecDepth 8192 in
theorem r91392 : state 91392 = (8837,382171274) := link 96 r91296 (by decide)
set_option maxRecDepth 8192 in
theorem r91488 : state 91488 = (8846,382994163) := link 96 r91392 (by decide)
set_option maxRecDepth 8192 in
theorem r91584 : state 91584 = (8855,383818042) := link 96 r91488 (by decide)
set_option maxRecDepth 8192 in
theorem r91680 : state 91680 = (8860,384276197) := link 96 r91584 (by decide)
set_option maxRecDepth 8192 in
theorem r91776 : state 91776 = (8867,384918316) := link 96 r91680 (by decide)
set_option maxRecDepth 8192 in
theorem r91872 : state 91872 = (8876,385744697) := link 96 r91776 (by decide)
set_option maxRecDepth 8192 in
theorem r91968 : state 91968 = (8885,386572118) := link 96 r91872 (by decide)
set_option maxRecDepth 8192 in
theorem r92064 : state 92064 = (8892,387216221) := link 96 r91968 (by decide)
set_option maxRecDepth 8192 in
theorem r92160 : state 92160 = (8899,387861014) := link 96 r92064 (by decide)
set_option maxRecDepth 8192 in
theorem r92256 : state 92256 = (8911,388967566) := link 96 r92160 (by decide)
set_option maxRecDepth 8192 in
theorem r92352 : state 92352 = (8917,389521440) := link 96 r92256 (by decide)
set_option maxRecDepth 8192 in
theorem r92448 : state 92448 = (8930,390722473) := link 96 r92352 (by decide)
set_option maxRecDepth 8192 in
theorem r92544 : state 92544 = (8937,391369838) := link 96 r92448 (by decide)
set_option maxRecDepth 8192 in
theorem r92640 : state 92640 = (8946,392203145) := link 96 r92544 (by decide)
set_option maxRecDepth 8192 in
theorem r92736 : state 92736 = (8958,393315333) := link 96 r92640 (by decide)
set_option maxRecDepth 8192 in
theorem r92832 : state 92832 = (8969,394335972) := link 96 r92736 (by decide)
set_option maxRecDepth 8192 in
theorem r92928 : state 92928 = (8978,395171909) := link 96 r92832 (by decide)
set_option maxRecDepth 8192 in
theorem r93024 : state 93024 = (8985,395822698) := link 96 r92928 (by decide)
set_option maxRecDepth 8192 in
theorem r93120 : state 93120 = (8994,396660419) := link 96 r93024 (by decide)
set_option maxRecDepth 8192 in
theorem r93216 : state 93216 = (9002,397405707) := link 96 r93120 (by decide)
set_option maxRecDepth 8192 in
theorem r93312 : state 93312 = (9013,398431598) := link 96 r93216 (by decide)
set_option maxRecDepth 8192 in
theorem r93408 : state 93408 = (9021,399178444) := link 96 r93312 (by decide)
set_option maxRecDepth 8192 in
theorem r93504 : state 93504 = (9031,400113184) := link 96 r93408 (by decide)
set_option maxRecDepth 8192 in
theorem r93600 : state 93600 = (9038,400768049) := link 96 r93504 (by decide)
set_option maxRecDepth 8192 in
theorem r93696 : state 93696 = (9043,401236206) := link 96 r93600 (by decide)
set_option maxRecDepth 8192 in
theorem r93792 : state 93792 = (9050,401892379) := link 96 r93696 (by decide)
set_option maxRecDepth 8192 in
theorem r93888 : state 93888 = (9056,402455435) := link 96 r93792 (by decide)
set_option maxRecDepth 8192 in
theorem r93984 : state 93984 = (9069,403676592) := link 96 r93888 (by decide)
set_option maxRecDepth 8192 in
theorem r94080 : state 94080 = (9077,404428886) := link 96 r93984 (by decide)
set_option maxRecDepth 8192 in
theorem r94176 : state 94176 = (9085,405181916) := link 96 r94080 (by decide)
set_option maxRecDepth 8192 in
theorem r94272 : state 94272 = (9091,405747286) := link 96 r94176 (by decide)
set_option maxRecDepth 8192 in
theorem r94368 : state 94368 = (9101,406690488) := link 96 r94272 (by decide)
set_option maxRecDepth 8192 in
theorem r94464 : state 94464 = (9111,407634734) := link 96 r94368 (by decide)
set_option maxRecDepth 8192 in
theorem r94560 : state 94560 = (9120,408485457) := link 96 r94464 (by decide)
set_option maxRecDepth 8192 in
theorem r94656 : state 94656 = (9129,409336908) := link 96 r94560 (by decide)
set_option maxRecDepth 8192 in
theorem r94752 : state 94752 = (9135,409905194) := link 96 r94656 (by decide)
set_option maxRecDepth 8192 in
theorem r94848 : state 94848 = (9146,410948083) := link 96 r94752 (by decide)
set_option maxRecDepth 8192 in
theorem r94944 : state 94944 = (9152,411517437) := link 96 r94848 (by decide)
set_option maxRecDepth 8192 in
theorem r95040 : state 95040 = (9161,412372350) := link 96 r94944 (by decide)
set_option maxRecDepth 8192 in
theorem r95136 : state 95136 = (9171,413323286) := link 96 r95040 (by decide)
set_option maxRecDepth 8192 in
theorem r95232 : state 95232 = (9180,414180005) := link 96 r95136 (by decide)
set_option maxRecDepth 8192 in
theorem r95328 : state 95328 = (9191,415228056) := link 96 r95232 (by decide)
set_option maxRecDepth 8192 in
theorem r95424 : state 95424 = (9198,415895773) := link 96 r95328 (by decide)
set_option maxRecDepth 8192 in
theorem r95520 : state 95520 = (9207,416754954) := link 96 r95424 (by decide)
set_option maxRecDepth 8192 in
theorem r95616 : state 95616 = (9216,417615011) := link 96 r95520 (by decide)
set_option maxRecDepth 8192 in
theorem r95712 : state 95712 = (9223,418284570) := link 96 r95616 (by decide)
set_option maxRecDepth 8192 in
theorem r95808 : state 95808 = (9235,419433678) := link 96 r95712 (by decide)
set_option maxRecDepth 8192 in
theorem r95904 : state 95904 = (9242,420104681) := link 96 r95808 (by decide)
set_option maxRecDepth 8192 in
theorem r96000 : state 96000 = (9252,421064171) := link 96 r95904 (by decide)
set_option maxRecDepth 8192 in
theorem r96096 : state 96096 = (9259,421736436) := link 96 r96000 (by decide)
set_option maxRecDepth 8192 in
theorem r96192 : state 96192 = (9266,422409503) := link 96 r96096 (by decide)
set_option maxRecDepth 8192 in
theorem r96288 : state 96288 = (9275,423275662) := link 96 r96192 (by decide)
set_option maxRecDepth 8192 in
theorem r96384 : state 96384 = (9283,424046294) := link 96 r96288 (by decide)
set_option maxRecDepth 8192 in
theorem r96480 : state 96480 = (9292,424914305) := link 96 r96384 (by decide)
set_option maxRecDepth 8192 in
theorem r96576 : state 96576 = (9299,425589936) := link 96 r96480 (by decide)
set_option maxRecDepth 8192 in
theorem r96672 : state 96672 = (9307,426362936) := link 96 r96576 (by decide)
set_option maxRecDepth 8192 in
theorem r96768 : state 96768 = (9315,427136812) := link 96 r96672 (by decide)
set_option maxRecDepth 8192 in
theorem r96864 : state 96864 = (9326,428201769) := link 96 r96768 (by decide)
set_option maxRecDepth 8192 in
theorem r96960 : state 96960 = (9332,428783323) := link 96 r96864 (by decide)
set_option maxRecDepth 8192 in
theorem r97056 : state 97056 = (9341,429656332) := link 96 r96960 (by decide)
set_option maxRecDepth 8192 in
theorem r97152 : state 97152 = (9347,430238984) := link 96 r97056 (by decide)
set_option maxRecDepth 8192 in
theorem r97248 : state 97248 = (9356,431113689) := link 96 r97152 (by decide)
set_option maxRecDepth 8192 in
theorem r97344 : state 97344 = (9361,431600162) := link 96 r97248 (by decide)
set_option maxRecDepth 8192 in
theorem r97440 : state 97440 = (9370,432476667) := link 96 r97344 (by decide)
set_option maxRecDepth 8192 in
theorem r97536 : state 97536 = (9378,433256517) := link 96 r97440 (by decide)
set_option maxRecDepth 8192 in
theorem r97632 : state 97632 = (9389,434329866) := link 96 r97536 (by decide)
set_option maxRecDepth 8192 in
theorem r97728 : state 97728 = (9394,434818237) := link 96 r97632 (by decide)
set_option maxRecDepth 8192 in
theorem r97824 : state 97824 = (9400,435404903) := link 96 r97728 (by decide)
set_option maxRecDepth 8192 in
theorem r97920 : state 97920 = (9411,436481384) := link 96 r97824 (by decide)
set_option maxRecDepth 8192 in
theorem r98016 : state 98016 = (9420,437363093) := link 96 r97920 (by decide)
set_option maxRecDepth 8192 in
theorem r98112 : state 98112 = (9426,437951437) := link 96 r98016 (by decide)
set_option maxRecDepth 8192 in
theorem r98208 : state 98208 = (9431,438442218) := link 96 r98112 (by decide)
set_option maxRecDepth 8192 in
theorem r98304 : state 98304 = (9439,439228252) := link 96 r98208 (by decide)
set_option maxRecDepth 8192 in
theorem r98400 : state 98400 = (9448,440113409) := link 96 r98304 (by decide)
set_option maxRecDepth 8192 in
theorem r98496 : state 98496 = (9459,441196340) := link 96 r98400 (by decide)
set_option maxRecDepth 8192 in
theorem r98592 : state 98592 = (9466,441886139) := link 96 r98496 (by decide)
set_option maxRecDepth 8192 in
theorem r98688 : state 98688 = (9473,442576596) := link 96 r98592 (by decide)
set_option maxRecDepth 8192 in
theorem r98784 : state 98784 = (9482,443465175) := link 96 r98688 (by decide)
set_option maxRecDepth 8192 in
theorem r98880 : state 98880 = (9490,444255887) := link 96 r98784 (by decide)
set_option maxRecDepth 8192 in
theorem r98976 : state 98976 = (9502,445442941) := link 96 r98880 (by decide)
set_option maxRecDepth 8192 in
theorem r99072 : state 99072 = (9510,446235061) := link 96 r98976 (by decide)
set_option maxRecDepth 8192 in
theorem r99168 : state 99168 = (9521,447325332) := link 96 r99072 (by decide)
set_option maxRecDepth 8192 in
theorem r99264 : state 99264 = (9530,448218341) := link 96 r99168 (by decide)
set_option maxRecDepth 8192 in
theorem r99360 : state 99360 = (9535,448714920) := link 96 r99264 (by decide)
set_option maxRecDepth 8192 in
theorem r99456 : state 99456 = (9544,449609503) := link 96 r99360 (by decide)
set_option maxRecDepth 8192 in
theorem r99552 : state 99552 = (9551,450306086) := link 96 r99456 (by decide)
set_option maxRecDepth 8192 in
theorem r99648 : state 99648 = (9560,451202421) := link 96 r99552 (by decide)
set_option maxRecDepth 8192 in
theorem r99744 : state 99744 = (9570,452199419) := link 96 r99648 (by decide)
set_option maxRecDepth 8192 in
theorem r99840 : state 99840 = (9580,453197477) := link 96 r99744 (by decide)
set_option maxRecDepth 8192 in
theorem r99936 : state 99936 = (9588,453996625) := link 96 r99840 (by decide)
set_option maxRecDepth 8192 in
theorem r100032 : state 100032 = (9594,454596559) := link 96 r99936 (by decide)
set_option maxRecDepth 8192 in
theorem r100128 : state 100128 = (9600,455196989) := link 96 r100032 (by decide)
set_option maxRecDepth 8192 in
theorem r100224 : state 100224 = (9609,456098576) := link 96 r100128 (by decide)
set_option maxRecDepth 8192 in
theorem r100320 : state 100320 = (9616,456800531) := link 96 r100224 (by decide)
set_option maxRecDepth 8192 in
theorem r100416 : state 100416 = (9626,457804265) := link 96 r100320 (by decide)
set_option maxRecDepth 8192 in
theorem r100512 : state 100512 = (9634,458608045) := link 96 r100416 (by decide)
set_option maxRecDepth 8192 in
theorem r100608 : state 100608 = (9642,459412387) := link 96 r100512 (by decide)
set_option maxRecDepth 8192 in
theorem r100704 : state 100704 = (9651,460318316) := link 96 r100608 (by decide)
set_option maxRecDepth 8192 in
theorem r100748 : state 100748 = (9654,460620537) := link 44 r100704 (by decide)
set_option maxRecDepth 8192 in
theorem r100800 : state 100800 = (9657,460922892) := link 52 r100748 (by decide)
set_option maxRecDepth 8192 in
theorem r100896 : state 100896 = (9663,461527856) := link 96 r100800 (by decide)
set_option maxRecDepth 8192 in
theorem r100992 : state 100992 = (9672,462436339) := link 96 r100896 (by decide)
set_option maxRecDepth 8192 in
theorem r101088 : state 101088 = (9679,463143590) := link 96 r100992 (by decide)
set_option maxRecDepth 8192 in
theorem r101184 : state 101184 = (9691,464357212) := link 96 r101088 (by decide)
set_option maxRecDepth 8192 in
theorem r101280 : state 101280 = (9699,465167068) := link 96 r101184 (by decide)
set_option maxRecDepth 8192 in
theorem r101376 : state 101376 = (9708,466078995) := link 96 r101280 (by decide)
set_option maxRecDepth 8192 in
theorem r101472 : state 101472 = (9716,466890329) := link 96 r101376 (by decide)
set_option maxRecDepth 8192 in
theorem r101568 : state 101568 = (9727,468006984) := link 96 r101472 (by decide)
set_option maxRecDepth 8192 in
theorem r101664 : state 101664 = (9736,468921535) := link 96 r101568 (by decide)
set_option maxRecDepth 8192 in
theorem r101760 : state 101760 = (9745,469837026) := link 96 r101664 (by decide)
set_option maxRecDepth 8192 in
theorem r101856 : state 101856 = (9752,470549699) := link 96 r101760 (by decide)
set_option maxRecDepth 8192 in
theorem r101952 : state 101952 = (9761,471466780) := link 96 r101856 (by decide)
set_option maxRecDepth 8192 in
theorem r102048 : state 102048 = (9772,472588793) := link 96 r101952 (by decide)
set_option maxRecDepth 8192 in
theorem r102144 : state 102144 = (9782,473609711) := link 96 r102048 (by decide)
set_option maxRecDepth 8192 in
theorem r102240 : state 102240 = (9792,474631671) := link 96 r102144 (by decide)
set_option maxRecDepth 8192 in
theorem r102336 : state 102336 = (9801,475552214) := link 96 r102240 (by decide)
set_option maxRecDepth 8192 in
theorem r102432 : state 102432 = (9807,476166490) := link 96 r102336 (by decide)
set_option maxRecDepth 8192 in
theorem r102528 : state 102528 = (9816,477088775) := link 96 r102432 (by decide)
set_option maxRecDepth 8192 in
theorem r102624 : state 102624 = (9826,478114465) := link 96 r102528 (by decide)
set_option maxRecDepth 8192 in
theorem r102720 : state 102720 = (9834,478935805) := link 96 r102624 (by decide)
set_option maxRecDepth 8192 in
theorem r102816 : state 102816 = (9840,479552499) := link 96 r102720 (by decide)
set_option maxRecDepth 8192 in
theorem r102912 : state 102912 = (9847,480272568) := link 96 r102816 (by decide)
set_option maxRecDepth 8192 in
theorem r103008 : state 103008 = (9855,481096252) := link 96 r102912 (by decide)
set_option maxRecDepth 8192 in
theorem r103104 : state 103104 = (9864,482023929) := link 96 r103008 (by decide)
set_option maxRecDepth 8192 in
theorem r103200 : state 103200 = (9869,482539724) := link 96 r103104 (by decide)
set_option maxRecDepth 8192 in
theorem r103296 : state 103296 = (9874,483055989) := link 96 r103200 (by decide)
set_option maxRecDepth 8192 in
theorem r103392 : state 103392 = (9881,483779432) := link 96 r103296 (by decide)
set_option maxRecDepth 8192 in
theorem r103488 : state 103488 = (9890,484710339) := link 96 r103392 (by decide)
set_option maxRecDepth 8192 in
theorem r103584 : state 103584 = (9899,485642342) := link 96 r103488 (by decide)
set_option maxRecDepth 8192 in
theorem r103680 : state 103680 = (9906,486367785) := link 96 r103584 (by decide)
set_option maxRecDepth 8192 in
theorem r103776 : state 103776 = (9912,486990047) := link 96 r103680 (by decide)
set_option maxRecDepth 8192 in
theorem r103872 : state 103872 = (9920,487820647) := link 96 r103776 (by decide)
set_option maxRecDepth 8192 in
theorem r103968 : state 103968 = (9927,488548152) := link 96 r103872 (by decide)
set_option maxRecDepth 8192 in
theorem r104064 : state 104064 = (9940,489900287) := link 96 r103968 (by decide)
set_option maxRecDepth 8192 in
theorem r104160 : state 104160 = (9948,490733221) := link 96 r104064 (by decide)
set_option maxRecDepth 8192 in
theorem r104256 : state 104256 = (9957,491671070) := link 96 r104160 (by decide)
set_option maxRecDepth 8192 in
theorem r104352 : state 104352 = (9965,492505552) := link 96 r104256 (by decide)
set_option maxRecDepth 8192 in
theorem r104448 : state 104448 = (9971,493131894) := link 96 r104352 (by decide)
set_option maxRecDepth 8192 in
theorem r104544 : state 104544 = (9980,494072387) := link 96 r104448 (by decide)
set_option maxRecDepth 8192 in
theorem r104640 : state 104640 = (9988,494909079) := link 96 r104544 (by decide)
set_option maxRecDepth 8192 in
theorem r104736 : state 104736 = (10000,496165411) := link 96 r104640 (by decide)
set_option maxRecDepth 8192 in
theorem r104832 : state 104832 = (10010,497213277) := link 96 r104736 (by decide)
set_option maxRecDepth 8192 in
theorem r104928 : state 104928 = (10017,497947444) := link 96 r104832 (by decide)
set_option maxRecDepth 8192 in
theorem r105024 : state 105024 = (10026,498892235) := link 96 r104928 (by decide)
set_option maxRecDepth 8192 in
theorem r105120 : state 105120 = (10031,499417578) := link 96 r105024 (by decide)
set_option maxRecDepth 8192 in
theorem r105216 : state 105216 = (10037,500048608) := link 96 r105120 (by decide)
set_option maxRecDepth 8192 in
theorem r105312 : state 105312 = (10045,500890616) := link 96 r105216 (by decide)
set_option maxRecDepth 8192 in
theorem r105408 : state 105408 = (10059,502365700) := link 96 r105312 (by decide)
set_option maxRecDepth 8192 in
theorem r105504 : state 105504 = (10065,502998546) := link 96 r105408 (by decide)
set_option maxRecDepth 8192 in
theorem r105600 : state 105600 = (10073,503842822) := link 96 r105504 (by decide)
set_option maxRecDepth 8192 in
theorem r105696 : state 105696 = (10083,504899278) := link 96 r105600 (by decide)
set_option maxRecDepth 8192 in
theorem r105792 : state 105792 = (10090,505639487) := link 96 r105696 (by decide)
set_option maxRecDepth 8192 in
theorem r105888 : state 105888 = (10095,506168750) := link 96 r105792 (by decide)
set_option maxRecDepth 8192 in
theorem r105984 : state 105984 = (10105,507228192) := link 96 r105888 (by decide)
set_option maxRecDepth 8192 in
theorem r106080 : state 106080 = (10110,507758285) := link 96 r105984 (by decide)
set_option maxRecDepth 8192 in
theorem r106176 : state 106176 = (10117,508501120) := link 96 r106080 (by decide)
set_option maxRecDepth 8192 in
theorem r106272 : state 106272 = (10126,509457037) := link 96 r106176 (by decide)
set_option maxRecDepth 8192 in
theorem r106368 : state 106368 = (10140,510945471) := link 96 r106272 (by decide)
set_option maxRecDepth 8192 in
theorem r106464 : state 106464 = (10150,512009665) := link 96 r106368 (by decide)
set_option maxRecDepth 8192 in
theorem r106560 : state 106560 = (10156,512648805) := link 96 r106464 (by decide)
set_option maxRecDepth 8192 in
theorem r106656 : state 106656 = (10162,513288549) := link 96 r106560 (by decide)
set_option maxRecDepth 8192 in
theorem r106752 : state 106752 = (10175,514675660) := link 96 r106656 (by decide)
set_option maxRecDepth 8192 in
theorem r106848 : state 106848 = (10182,515423147) := link 96 r106752 (by decide)
set_option maxRecDepth 8192 in
theorem r106944 : state 106944 = (10192,516492003) := link 96 r106848 (by decide)
set_option maxRecDepth 8192 in
theorem r107040 : state 107040 = (10200,517347859) := link 96 r106944 (by decide)
set_option maxRecDepth 8192 in
theorem r107136 : state 107136 = (10210,518418717) := link 96 r107040 (by decide)
set_option maxRecDepth 8192 in
theorem r107232 : state 107232 = (10217,519169042) := link 96 r107136 (by decide)
set_option maxRecDepth 8192 in
theorem r107328 : state 107328 = (10224,519919989) := link 96 r107232 (by decide)
set_option maxRecDepth 8192 in
theorem r107424 : state 107424 = (10229,520456760) := link 96 r107328 (by decide)
set_option maxRecDepth 8192 in
theorem r107520 : state 107520 = (10236,521209059) := link 96 r107424 (by decide)
set_option maxRecDepth 8192 in
theorem r107616 : state 107616 = (10241,521747014) := link 96 r107520 (by decide)
set_option maxRecDepth 8192 in
theorem r107712 : state 107712 = (10248,522500673) := link 96 r107616 (by decide)
set_option maxRecDepth 8192 in
theorem r107808 : state 107808 = (10257,523470412) := link 96 r107712 (by decide)
set_option maxRecDepth 8192 in
theorem r107904 : state 107904 = (10267,524549036) := link 96 r107808 (by decide)
set_option maxRecDepth 8192 in
theorem r108000 : state 108000 = (10274,525304729) := link 96 r107904 (by decide)
set_option maxRecDepth 8192 in
theorem r108096 : state 108096 = (10283,526277090) := link 96 r108000 (by decide)
set_option maxRecDepth 8192 in
theorem r108192 : state 108192 = (10292,527250421) := link 96 r108096 (by decide)
set_option maxRecDepth 8192 in
theorem r108288 : state 108288 = (10302,528332769) := link 96 r108192 (by decide)
set_option maxRecDepth 8192 in
theorem r108384 : state 108384 = (10310,529199457) := link 96 r108288 (by decide)
set_option maxRecDepth 8192 in
theorem r108480 : state 108480 = (10317,529958512) := link 96 r108384 (by decide)
set_option maxRecDepth 8192 in
theorem r108576 : state 108576 = (10327,531043812) := link 96 r108480 (by decide)
set_option maxRecDepth 8192 in
theorem r108672 : state 108672 = (10332,531586959) := link 96 r108576 (by decide)
set_option maxRecDepth 8192 in
theorem r108768 : state 108768 = (10339,532348030) := link 96 r108672 (by decide)
set_option maxRecDepth 8192 in
theorem r108864 : state 108864 = (10347,533218496) := link 96 r108768 (by decide)
set_option maxRecDepth 8192 in
theorem r108960 : state 108960 = (10361,534743260) := link 96 r108864 (by decide)
set_option maxRecDepth 8192 in
theorem r109056 : state 109056 = (10369,535615250) := link 96 r108960 (by decide)
set_option maxRecDepth 8192 in
theorem r109152 : state 109152 = (10379,536706378) := link 96 r109056 (by decide)
set_option maxRecDepth 8192 in
theorem r109248 : state 109248 = (10386,537470717) := link 96 r109152 (by decide)
set_option maxRecDepth 8192 in
theorem r109344 : state 109344 = (10394,538345081) := link 96 r109248 (by decide)
set_option maxRecDepth 8192 in
theorem r109440 : state 109440 = (10403,539329578) := link 96 r109344 (by decide)
set_option maxRecDepth 8192 in
theorem r109536 : state 109536 = (10412,540314887) := link 96 r109440 (by decide)
set_option maxRecDepth 8192 in
theorem r109632 : state 109632 = (10423,541520276) := link 96 r109536 (by decide)
set_option maxRecDepth 8192 in
theorem r109728 : state 109728 = (10429,542178350) := link 96 r109632 (by decide)
set_option maxRecDepth 8192 in
theorem r109824 : state 109824 = (10435,542837050) := link 96 r109728 (by decide)
set_option maxRecDepth 8192 in
theorem r109920 : state 109920 = (10449,544375228) := link 96 r109824 (by decide)
set_option maxRecDepth 8192 in
theorem r110016 : state 110016 = (10453,544815056) := link 96 r109920 (by decide)
set_option maxRecDepth 8192 in
theorem r110112 : state 110112 = (10461,545695460) := link 96 r110016 (by decide)
set_option maxRecDepth 8192 in
theorem r110208 : state 110208 = (10465,546136052) := link 96 r110112 (by decide)
set_option maxRecDepth 8192 in
theorem r110304 : state 110304 = (10474,547128369) := link 96 r110208 (by decide)
set_option maxRecDepth 8192 in
theorem r110400 : state 110400 = (10479,547680022) := link 96 r110304 (by decide)
set_option maxRecDepth 8192 in
theorem r110496 : state 110496 = (10487,548563656) := link 96 r110400 (by decide)
set_option maxRecDepth 8192 in
theorem r110592 : state 110592 = (10499,549890260) := link 96 r110496 (by decide)
set_option maxRecDepth 8192 in
theorem r110688 : state 110688 = (10508,550885941) := link 96 r110592 (by decide)
set_option maxRecDepth 8192 in
theorem r110784 : state 110784 = (10515,551661162) := link 96 r110688 (by decide)
set_option maxRecDepth 8192 in
theorem r110880 : state 110880 = (10522,552437013) := link 96 r110784 (by decide)
set_option maxRecDepth 8192 in
theorem r110976 : state 110976 = (10534,553768129) := link 96 r110880 (by decide)
set_option maxRecDepth 8192 in
theorem r111072 : state 111072 = (10541,554545300) := link 96 r110976 (by decide)
set_option maxRecDepth 8192 in
theorem r111168 : state 111168 = (10549,555434262) := link 96 r111072 (by decide)
set_option maxRecDepth 8192 in
theorem r111264 : state 111264 = (10557,556324040) := link 96 r111168 (by decide)
set_option maxRecDepth 8192 in
theorem r111360 : state 111360 = (10565,557214546) := link 96 r111264 (by decide)
set_option maxRecDepth 8192 in
theorem r111456 : state 111456 = (10571,557883068) := link 96 r111360 (by decide)
set_option maxRecDepth 8192 in
theorem r111552 : state 111552 = (10580,558886605) := link 96 r111456 (by decide)
set_option maxRecDepth 8192 in
theorem r111648 : state 111648 = (10588,559779467) := link 96 r111552 (by decide)
set_option maxRecDepth 8192 in
theorem r111744 : state 111744 = (10595,560561328) := link 96 r111648 (by decide)
set_option maxRecDepth 8192 in
theorem r111840 : state 111840 = (10606,561791079) := link 96 r111744 (by decide)
set_option maxRecDepth 8192 in
theorem r111936 : state 111936 = (10614,562686111) := link 96 r111840 (by decide)
set_option maxRecDepth 8192 in
theorem r112032 : state 112032 = (10622,563581969) := link 96 r111936 (by decide)
set_option maxRecDepth 8192 in
theorem r112128 : state 112128 = (10630,564478685) := link 96 r112032 (by decide)
set_option maxRecDepth 8192 in
theorem r112224 : state 112224 = (10639,565488292) := link 96 r112128 (by decide)
set_option maxRecDepth 8192 in
theorem r112320 : state 112320 = (10650,566723239) := link 96 r112224 (by decide)
set_option maxRecDepth 8192 in
theorem r112416 : state 112416 = (10659,567734446) := link 96 r112320 (by decide)
set_option maxRecDepth 8192 in
theorem r112512 : state 112512 = (10664,568296823) := link 96 r112416 (by decide)
set_option maxRecDepth 8192 in
theorem r112608 : state 112608 = (10673,569310022) := link 96 r112512 (by decide)
set_option maxRecDepth 8192 in
theorem r112704 : state 112704 = (10679,569985984) := link 96 r112608 (by decide)
set_option maxRecDepth 8192 in
theorem r112800 : state 112800 = (10685,570662598) := link 96 r112704 (by decide)
set_option maxRecDepth 8192 in
theorem r112896 : state 112896 = (10690,571226815) := link 96 r112800 (by decide)
set_option maxRecDepth 8192 in
theorem r112992 : state 112992 = (10700,572356141) := link 96 r112896 (by decide)
set_option maxRecDepth 8192 in
theorem r113088 : state 113088 = (10712,573712595) := link 96 r112992 (by decide)
set_option maxRecDepth 8192 in
theorem r113184 : state 113184 = (10728,575522859) := link 96 r113088 (by decide)
set_option maxRecDepth 8192 in
theorem r113280 : state 113280 = (10734,576202209) := link 96 r113184 (by decide)
set_option maxRecDepth 8192 in
theorem r113376 : state 113376 = (10742,577108943) := link 96 r113280 (by decide)
set_option maxRecDepth 8192 in
theorem r113472 : state 113472 = (10748,577789481) := link 96 r113376 (by decide)
set_option maxRecDepth 8192 in
theorem r113568 : state 113568 = (10756,578697681) := link 96 r113472 (by decide)
set_option maxRecDepth 8192 in
theorem r113664 : state 113664 = (10761,579265820) := link 96 r113568 (by decide)
set_option maxRecDepth 8192 in
theorem r113760 : state 113760 = (10768,580061901) := link 96 r113664 (by decide)
set_option maxRecDepth 8192 in
theorem r113856 : state 113856 = (10777,581086106) := link 96 r113760 (by decide)
set_option maxRecDepth 8192 in
theorem r113952 : state 113952 = (10784,581883509) := link 96 r113856 (by decide)
set_option maxRecDepth 8192 in
theorem r114048 : state 114048 = (10794,583023499) := link 96 r113952 (by decide)
set_option maxRecDepth 8192 in
theorem r114144 : state 114144 = (10801,583822144) := link 96 r114048 (by decide)
set_option maxRecDepth 8192 in
theorem r114218 : state 114218 = (10809,584735638) := link 74 r114144 (by decide)
set_option maxRecDepth 8192 in
theorem r114240 : state 114240 = (10811,584964088) := link 22 r114218 (by decide)
set_option maxRecDepth 8192 in
theorem r114336 : state 114336 = (10819,585878432) := link 96 r114240 (by decide)
set_option maxRecDepth 8192 in
theorem r114432 : state 114432 = (10824,586450349) := link 96 r114336 (by decide)
set_option maxRecDepth 8192 in
theorem r114528 : state 114528 = (10830,587137199) := link 96 r114432 (by decide)
set_option maxRecDepth 8192 in
theorem r114624 : state 114624 = (10839,588168470) := link 96 r114528 (by decide)
set_option maxRecDepth 8192 in
theorem r114720 : state 114720 = (10849,589315166) := link 96 r114624 (by decide)
set_option maxRecDepth 8192 in
theorem r114816 : state 114816 = (10859,590462904) := link 96 r114720 (by decide)
set_option maxRecDepth 8192 in
theorem r114912 : state 114912 = (10866,591266943) := link 96 r114816 (by decide)
set_option maxRecDepth 8192 in
theorem r115008 : state 115008 = (10872,591956735) := link 96 r114912 (by decide)
set_option maxRecDepth 8192 in
theorem r115104 : state 115104 = (10880,592877151) := link 96 r115008 (by decide)
set_option maxRecDepth 8192 in
theorem r115200 : state 115200 = (10888,593798301) := link 96 r115104 (by decide)
set_option maxRecDepth 8192 in
theorem r115296 : state 115296 = (10895,594604960) := link 96 r115200 (by decide)
set_option maxRecDepth 8192 in
theorem r115392 : state 115392 = (10906,595873575) := link 96 r115296 (by decide)
set_option maxRecDepth 8192 in
theorem r115488 : state 115488 = (10912,596566223) := link 96 r115392 (by decide)
set_option maxRecDepth 8192 in
theorem r115584 : state 115584 = (10919,597374990) := link 96 r115488 (by decide)
set_option maxRecDepth 8192 in
theorem r115680 : state 115680 = (10929,598531260) := link 96 r115584 (by decide)
set_option maxRecDepth 8192 in
theorem r115776 : state 115776 = (10938,599572965) := link 96 r115680 (by decide)
set_option maxRecDepth 8192 in
theorem r115872 : state 115872 = (10951,601078630) := link 96 r115776 (by decide)
set_option maxRecDepth 8192 in
theorem r115968 : state 115968 = (10961,602237664) := link 96 r115872 (by decide)
set_option maxRecDepth 8192 in
theorem r116064 : state 116064 = (10968,603049735) := link 96 r115968 (by decide)
set_option maxRecDepth 8192 in
theorem r116160 : state 116160 = (10976,603978675) := link 96 r116064 (by decide)
set_option maxRecDepth 8192 in
theorem r116256 : state 116256 = (10983,604792082) := link 96 r116160 (by decide)
set_option maxRecDepth 8192 in
theorem r116352 : state 116352 = (10991,605722474) := link 96 r116256 (by decide)
set_option maxRecDepth 8192 in
theorem r116448 : state 116448 = (11000,606770133) := link 96 r116352 (by decide)
set_option maxRecDepth 8192 in
theorem r116544 : state 116544 = (11009,607818686) := link 96 r116448 (by decide)
set_option maxRecDepth 8192 in
theorem r116640 : state 116640 = (11013,608285046) := link 96 r116544 (by decide)
set_option maxRecDepth 8192 in
theorem r116736 : state 116736 = (11021,609218580) := link 96 r116640 (by decide)
set_option maxRecDepth 8192 in
theorem r116832 : state 116832 = (11029,610152894) := link 96 r116736 (by decide)
set_option maxRecDepth 8192 in
theorem r116928 : state 116928 = (11037,611087988) := link 96 r116832 (by decide)
set_option maxRecDepth 8192 in
theorem r117024 : state 117024 = (11047,612257734) := link 96 r116928 (by decide)
set_option maxRecDepth 8192 in
theorem r117120 : state 117120 = (11055,613194308) := link 96 r117024 (by decide)
set_option maxRecDepth 8192 in
theorem r117216 : state 117216 = (11063,614131694) := link 96 r117120 (by decide)
set_option maxRecDepth 8192 in
theorem r117312 : state 117312 = (11071,615069764) := link 96 r117216 (by decide)
set_option maxRecDepth 8192 in
theorem r117408 : state 117408 = (11079,616008590) := link 96 r117312 (by decide)
set_option maxRecDepth 8192 in
theorem r117504 : state 117504 = (11087,616948240) := link 96 r117408 (by decide)
set_option maxRecDepth 8192 in
theorem r117600 : state 117600 = (11095,617888588) := link 96 r117504 (by decide)
set_option maxRecDepth 8192 in
theorem r117696 : state 117696 = (11102,618712149) := link 96 r117600 (by decide)
set_option maxRecDepth 8192 in
theorem r117792 : state 117792 = (11114,620125051) := link 96 r117696 (by decide)
set_option maxRecDepth 8192 in
theorem r117888 : state 117888 = (11124,621303473) := link 96 r117792 (by decide)
set_option maxRecDepth 8192 in
theorem r117984 : state 117984 = (11133,622364914) := link 96 r117888 (by decide)
set_option maxRecDepth 8192 in
theorem r118080 : state 118080 = (11141,623309176) := link 96 r117984 (by decide)
set_option maxRecDepth 8192 in
theorem r118176 : state 118176 = (11148,624136127) := link 96 r118080 (by decide)
set_option maxRecDepth 8192 in
theorem r118272 : state 118272 = (11156,625081967) := link 96 r118176 (by decide)
set_option maxRecDepth 8192 in
theorem r118368 : state 118368 = (11161,625673518) := link 96 r118272 (by decide)
set_option maxRecDepth 8192 in
theorem r118464 : state 118464 = (11172,626976091) := link 96 r118368 (by decide)
set_option maxRecDepth 8192 in
theorem r118560 : state 118560 = (11177,627568676) := link 96 r118464 (by decide)
set_option maxRecDepth 8192 in
theorem r118656 : state 118656 = (11184,628398895) := link 96 r118560 (by decide)
set_option maxRecDepth 8192 in
theorem r118752 : state 118752 = (11195,629704620) := link 96 r118656 (by decide)
set_option maxRecDepth 8192 in
theorem r118848 : state 118848 = (11202,630536257) := link 96 r118752 (by decide)
set_option maxRecDepth 8192 in
theorem r118944 : state 118944 = (11212,631725261) := link 96 r118848 (by decide)
set_option maxRecDepth 8192 in
theorem r119040 : state 119040 = (11217,632320300) := link 96 r118944 (by decide)
set_option maxRecDepth 8192 in
theorem r119136 : state 119136 = (11228,633630299) := link 96 r119040 (by decide)
set_option maxRecDepth 8192 in
theorem r119232 : state 119232 = (11234,634345411) := link 96 r119136 (by decide)
set_option maxRecDepth 8192 in
theorem r119328 : state 119328 = (11244,635538203) := link 96 r119232 (by decide)
set_option maxRecDepth 8192 in
theorem r119424 : state 119424 = (11249,636135150) := link 96 r119328 (by decide)
set_option maxRecDepth 8192 in
theorem r119520 : state 119520 = (11254,636732531) := link 96 r119424 (by decide)
set_option maxRecDepth 8192 in
theorem r119616 : state 119616 = (11262,637689055) := link 96 r119520 (by decide)
set_option maxRecDepth 8192 in
theorem r119712 : state 119712 = (11274,639125025) := link 96 r119616 (by decide)
set_option maxRecDepth 8192 in
theorem r119808 : state 119808 = (11282,640083115) := link 96 r119712 (by decide)
set_option maxRecDepth 8192 in
theorem r119904 : state 119904 = (11292,641281575) := link 96 r119808 (by decide)
set_option maxRecDepth 8192 in
theorem r120000 : state 120000 = (11301,642361192) := link 96 r119904 (by decide)
set_option maxRecDepth 8192 in
theorem r120096 : state 120096 = (11310,643441671) := link 96 r120000 (by decide)
set_option maxRecDepth 8192 in
theorem r120192 : state 120192 = (11317,644282660) := link 96 r120096 (by decide)
set_option maxRecDepth 8192 in
theorem r120288 : state 120288 = (11325,645244524) := link 96 r120192 (by decide)
set_option maxRecDepth 8192 in
theorem r120384 : state 120384 = (11332,646086869) := link 96 r120288 (by decide)
set_option maxRecDepth 8192 in
theorem r120480 : state 120480 = (11339,646929802) := link 96 r120384 (by decide)
set_option maxRecDepth 8192 in
theorem r120576 : state 120576 = (11346,647773595) := link 96 r120480 (by decide)
set_option maxRecDepth 8192 in
theorem r120672 : state 120672 = (11355,648859228) := link 96 r120576 (by decide)
set_option maxRecDepth 8192 in
theorem r120768 : state 120768 = (11366,650187183) := link 96 r120672 (by decide)
set_option maxRecDepth 8192 in
theorem r120864 : state 120864 = (11375,651274636) := link 96 r120768 (by decide)
set_option maxRecDepth 8192 in
theorem r120960 : state 120960 = (11387,652725612) := link 96 r120864 (by decide)
set_option maxRecDepth 8192 in
theorem r121056 : state 121056 = (11395,653693686) := link 96 r120960 (by decide)
set_option maxRecDepth 8192 in
theorem r121152 : state 121152 = (11402,654541371) := link 96 r121056 (by decide)
set_option maxRecDepth 8192 in
theorem r121248 : state 121248 = (11408,655268467) := link 96 r121152 (by decide)
set_option maxRecDepth 8192 in
theorem r121344 : state 121344 = (11419,656602784) := link 96 r121248 (by decide)
set_option maxRecDepth 8192 in
theorem r121440 : state 121440 = (11428,657695219) := link 96 r121344 (by decide)
set_option maxRecDepth 8192 in
theorem r121536 : state 121536 = (11438,658910071) := link 96 r121440 (by decide)
set_option maxRecDepth 8192 in
theorem r121632 : state 121632 = (11449,660247516) := link 96 r121536 (by decide)
set_option maxRecDepth 8192 in
theorem r121728 : state 121728 = (11457,661220990) := link 96 r121632 (by decide)
set_option maxRecDepth 8192 in
theorem r121824 : state 121824 = (11460,661586329) := link 96 r121728 (by decide)
set_option maxRecDepth 8192 in
theorem r121920 : state 121920 = (11466,662317573) := link 96 r121824 (by decide)
set_option maxRecDepth 8192 in
theorem r122016 : state 122016 = (11476,663537193) := link 96 r121920 (by decide)
set_option maxRecDepth 8192 in
theorem r122112 : state 122112 = (11487,664879736) := link 96 r122016 (by decide)
set_option maxRecDepth 8192 in
theorem r122208 : state 122208 = (11496,665979231) := link 96 r122112 (by decide)
set_option maxRecDepth 8192 in
theorem r122304 : state 122304 = (11505,667079522) := link 96 r122208 (by decide)
set_option maxRecDepth 8192 in
theorem r122400 : state 122400 = (11514,668180771) := link 96 r122304 (by decide)
set_option maxRecDepth 8192 in
theorem r122496 : state 122496 = (11521,669037954) := link 96 r122400 (by decide)
set_option maxRecDepth 8192 in
theorem r122592 : state 122592 = (11530,670140721) := link 96 r122496 (by decide)
set_option maxRecDepth 8192 in
theorem r122688 : state 122688 = (11537,670999104) := link 96 r122592 (by decide)
set_option maxRecDepth 8192 in
theorem r122744 : state 122744 = (11542,671612701) := link 56 r122688 (by decide)
set_option maxRecDepth 8192 in
theorem r122784 : state 122784 = (11545,671980992) := link 40 r122744 (by decide)
set_option maxRecDepth 8192 in
theorem r122880 : state 122880 = (11554,673086545) := link 96 r122784 (by decide)
set_option maxRecDepth 8192 in
theorem r122976 : state 122976 = (11563,674192956) := link 96 r122880 (by decide)
set_option maxRecDepth 8192 in
theorem r123072 : state 123072 = (11569,674931120) := link 96 r122976 (by decide)
set_option maxRecDepth 8192 in
theorem r123168 : state 123168 = (11576,675792875) := link 96 r123072 (by decide)
set_option maxRecDepth 8192 in
theorem r123264 : state 123264 = (11584,676778591) := link 96 r123168 (by decide)
set_option maxRecDepth 8192 in
theorem r123360 : state 123360 = (11590,677518431) := link 96 r123264 (by decide)
set_option maxRecDepth 8192 in
theorem r123456 : state 123456 = (11601,678875932) := link 96 r123360 (by decide)
set_option maxRecDepth 8192 in
theorem r123552 : state 123552 = (11611,680110996) := link 96 r123456 (by decide)
set_option maxRecDepth 8192 in
theorem r123648 : state 123648 = (11619,681099794) := link 96 r123552 (by decide)
set_option maxRecDepth 8192 in
theorem r123744 : state 123744 = (11630,682460507) := link 96 r123648 (by decide)
set_option maxRecDepth 8192 in
theorem r123840 : state 123840 = (11638,683450945) := link 96 r123744 (by decide)
set_option maxRecDepth 8192 in
theorem r123936 : state 123936 = (11644,684194313) := link 96 r123840 (by decide)
set_option maxRecDepth 8192 in
theorem r124032 : state 124032 = (11653,685310150) := link 96 r123936 (by decide)
set_option maxRecDepth 8192 in
theorem r124128 : state 124128 = (11658,685930645) := link 96 r124032 (by decide)
set_option maxRecDepth 8192 in
theorem r124224 : state 124224 = (11668,687172357) := link 96 r124128 (by decide)
set_option maxRecDepth 8192 in
theorem r124320 : state 124320 = (11677,688290862) := link 96 r124224 (by decide)
set_option maxRecDepth 8192 in
theorem r124416 : state 124416 = (11684,689161311) := link 96 r124320 (by decide)
set_option maxRecDepth 8192 in
theorem r124512 : state 124512 = (11693,690281436) := link 96 r124416 (by decide)
set_option maxRecDepth 8192 in
theorem r124608 : state 124608 = (11701,691277868) := link 96 r124512 (by decide)
set_option maxRecDepth 8192 in
theorem r124704 : state 124704 = (11709,692275260) := link 96 r124608 (by decide)
set_option maxRecDepth 8192 in
theorem r124800 : state 124800 = (11721,693772422) := link 96 r124704 (by decide)
set_option maxRecDepth 8192 in
theorem r124896 : state 124896 = (11725,694271764) := link 96 r124800 (by decide)
set_option maxRecDepth 8192 in
theorem r124992 : state 124992 = (11734,695396285) := link 96 r124896 (by decide)
set_option maxRecDepth 8192 in
theorem r125088 : state 125088 = (11739,696021450) := link 96 r124992 (by decide)
set_option maxRecDepth 8192 in
theorem r125184 : state 125184 = (11749,697272704) := link 96 r125088 (by decide)
set_option maxRecDepth 8192 in
theorem r125280 : state 125280 = (11758,698399753) := link 96 r125184 (by decide)
set_option maxRecDepth 8192 in
theorem r125376 : state 125376 = (11766,699402345) := link 96 r125280 (by decide)
set_option maxRecDepth 8192 in
theorem r125472 : state 125472 = (11775,700531138) := link 96 r125376 (by decide)
set_option maxRecDepth 8192 in
theorem r125568 : state 125568 = (11781,701284268) := link 96 r125472 (by decide)
set_option maxRecDepth 8192 in
theorem r125664 : state 125664 = (11790,702414911) := link 96 r125568 (by decide)
set_option maxRecDepth 8192 in
theorem r125760 : state 125760 = (11801,703797742) := link 96 r125664 (by decide)
set_option maxRecDepth 8192 in
theorem r125856 : state 125856 = (11807,704552536) := link 96 r125760 (by decide)
set_option maxRecDepth 8192 in
theorem r125952 : state 125952 = (11816,705685733) := link 96 r125856 (by decide)
set_option maxRecDepth 8192 in
theorem r126048 : state 126048 = (11827,707071878) := link 96 r125952 (by decide)
set_option maxRecDepth 8192 in
theorem r126144 : state 126144 = (11834,707954629) := link 96 r126048 (by decide)
set_option maxRecDepth 8192 in
theorem r126240 : state 126240 = (11842,708964275) := link 96 r126144 (by decide)
set_option maxRecDepth 8192 in
theorem r126336 : state 126336 = (11849,709848302) := link 96 r126240 (by decide)
set_option maxRecDepth 8192 in
theorem r126432 : state 126432 = (11855,710606506) := link 96 r126336 (by decide)
set_option maxRecDepth 8192 in
theorem r126528 : state 126528 = (11866,711997741) := link 96 r126432 (by decide)
set_option maxRecDepth 8192 in
theorem r126624 : state 126624 = (11873,712883788) := link 96 r126528 (by decide)
set_option maxRecDepth 8192 in
theorem r126720 : state 126720 = (11881,713897222) := link 96 r126624 (by decide)
set_option maxRecDepth 8192 in
theorem r126816 : state 126816 = (11888,714784487) := link 96 r126720 (by decide)
set_option maxRecDepth 8192 in
theorem r126912 : state 126912 = (11894,715545543) := link 96 r126816 (by decide)
set_option maxRecDepth 8192 in
theorem r127008 : state 127008 = (11901,716434188) := link 96 r126912 (by decide)
set_option maxRecDepth 8192 in
theorem r127104 : state 127104 = (11908,717323603) := link 96 r127008 (by decide)
set_option maxRecDepth 8192 in
theorem r127200 : state 127200 = (11914,718086507) := link 96 r127104 (by decide)
set_option maxRecDepth 8192 in
theorem r127296 : state 127296 = (11925,719486276) := link 96 r127200 (by decide)
set_option maxRecDepth 8192 in
theorem r127392 : state 127392 = (11932,720377605) := link 96 r127296 (by decide)
set_option maxRecDepth 8192 in
theorem r127488 : state 127488 = (11939,721269698) := link 96 r127392 (by decide)
set_option maxRecDepth 8192 in
theorem r127584 : state 127584 = (11946,722162479) := link 96 r127488 (by decide)
set_option maxRecDepth 8192 in
theorem r127680 : state 127680 = (11958,723694081) := link 96 r127584 (by decide)
set_option maxRecDepth 8192 in
theorem r127776 : state 127776 = (11969,725099002) := link 96 r127680 (by decide)
set_option maxRecDepth 8192 in
theorem r127872 : state 127872 = (11978,726249481) := link 96 r127776 (by decide)
set_option maxRecDepth 8192 in
theorem r127968 : state 127968 = (11984,727016947) := link 96 r127872 (by decide)
set_option maxRecDepth 8192 in
theorem r128064 : state 128064 = (11991,727913050) := link 96 r127968 (by decide)
set_option maxRecDepth 8192 in
theorem r128160 : state 128160 = (11998,728809951) := link 96 r128064 (by decide)
set_option maxRecDepth 8192 in
theorem r128256 : state 128256 = (12006,729835627) := link 96 r128160 (by decide)
set_option maxRecDepth 8192 in
theorem r128352 : state 128352 = (12017,731247072) := link 96 r128256 (by decide)
set_option maxRecDepth 8192 in
theorem r128448 : state 128448 = (12025,732274322) := link 96 r128352 (by decide)
set_option maxRecDepth 8192 in
theorem r128544 : state 128544 = (12035,733559170) := link 96 r128448 (by decide)
set_option maxRecDepth 8192 in
theorem r128640 : state 128640 = (12043,734587876) := link 96 r128544 (by decide)
set_option maxRecDepth 8192 in
theorem r128736 : state 128736 = (12051,735617294) := link 96 r128640 (by decide)
set_option maxRecDepth 8192 in
theorem r128832 : state 128832 = (12058,736518781) := link 96 r128736 (by decide)
set_option maxRecDepth 8192 in
theorem r128928 : state 128928 = (12066,737549747) := link 96 r128832 (by decide)
set_option maxRecDepth 8192 in
theorem r129024 : state 129024 = (12079,739226456) := link 96 r128928 (by decide)
set_option maxRecDepth 8192 in
theorem r129120 : state 129120 = (12087,740259104) := link 96 r129024 (by decide)
set_option maxRecDepth 8192 in
theorem r129216 : state 129216 = (12094,741163307) := link 96 r129120 (by decide)
set_option maxRecDepth 8192 in
theorem r129312 : state 129312 = (12103,742326670) := link 96 r129216 (by decide)
set_option maxRecDepth 8192 in
theorem r129408 : state 129408 = (12110,743232215) := link 96 r129312 (by decide)
set_option maxRecDepth 8192 in
theorem r129504 : state 129504 = (12120,744526839) := link 96 r129408 (by decide)
set_option maxRecDepth 8192 in
theorem r129582 : state 129582 = (12128,745563127) := link 78 r129504 (by decide)
set_option maxRecDepth 8192 in
theorem r129600 : state 129600 = (12131,745951896) := link 18 r129582 (by decide)
set_option maxRecDepth 8192 in
theorem r129696 : state 129696 = (12137,746729718) := link 96 r129600 (by decide)
set_option maxRecDepth 8192 in
theorem r129792 : state 129792 = (12145,747767652) := link 96 r129696 (by decide)
set_option maxRecDepth 8192 in
theorem r129888 : state 129888 = (12150,748416829) := link 96 r129792 (by decide)
set_option maxRecDepth 8192 in
theorem r129984 : state 129984 = (12159,749586246) := link 96 r129888 (by decide)
set_option maxRecDepth 8192 in
theorem r130080 : state 130080 = (12168,750756669) := link 96 r129984 (by decide)
set_option maxRecDepth 8192 in
theorem r130176 : state 130176 = (12174,751537421) := link 96 r130080 (by decide)
set_option maxRecDepth 8192 in
theorem r130272 : state 130272 = (12184,752839719) := link 96 r130176 (by decide)
set_option maxRecDepth 8192 in
theorem r130368 : state 130368 = (12192,753882367) := link 96 r130272 (by decide)
set_option maxRecDepth 8192 in
theorem r130464 : state 130464 = (12201,755056100) := link 96 r130368 (by decide)
set_option maxRecDepth 8192 in
theorem r130560 : state 130560 = (12211,756361202) := link 96 r130464 (by decide)
set_option maxRecDepth 8192 in
theorem r130656 : state 130656 = (12221,757667456) := link 96 r130560 (by decide)
set_option maxRecDepth 8192 in
theorem r130752 : state 130752 = (12227,758451602) := link 96 r130656 (by decide)
set_option maxRecDepth 8192 in
theorem r130848 : state 130848 = (12236,759628889) := link 96 r130752 (by decide)
set_option maxRecDepth 8192 in
theorem r130944 : state 130944 = (12239,760021548) := link 96 r130848 (by decide)
set_option maxRecDepth 8192 in
theorem r131040 : state 131040 = (12247,761069458) := link 96 r130944 (by decide)
set_option maxRecDepth 8192 in
theorem r131136 : state 131136 = (12255,762118146) := link 96 r131040 (by decide)
set_option maxRecDepth 8192 in
theorem r131232 : state 131232 = (12262,763036477) := link 96 r131136 (by decide)
set_option maxRecDepth 8192 in
theorem r131328 : state 131328 = (12271,764218086) := link 96 r131232 (by decide)
set_option maxRecDepth 8192 in
theorem r131424 : state 131424 = (12276,764874971) := link 96 r131328 (by decide)
set_option maxRecDepth 8192 in
theorem r131520 : state 131520 = (12288,766452645) := link 96 r131424 (by decide)
set_option maxRecDepth 8192 in
theorem r131616 : state 131616 = (12293,767110532) := link 96 r131520 (by decide)
set_option maxRecDepth 8192 in
theorem r131712 : state 131712 = (12302,768295533) := link 96 r131616 (by decide)
set_option maxRecDepth 8192 in
theorem r131808 : state 131808 = (12312,769613135) := link 96 r131712 (by decide)
set_option maxRecDepth 8192 in
theorem r131904 : state 131904 = (12319,770536204) := link 96 r131808 (by decide)
set_option maxRecDepth 8192 in
theorem r132000 : state 132000 = (12327,771591728) := link 96 r131904 (by decide)
set_option maxRecDepth 8192 in
theorem r132096 : state 132096 = (12333,772383974) := link 96 r132000 (by decide)
set_option maxRecDepth 8192 in
theorem r132192 : state 132192 = (12341,773441086) := link 96 r132096 (by decide)
set_option maxRecDepth 8192 in
theorem r132288 : state 132288 = (12350,774631325) := link 96 r132192 (by decide)
set_option maxRecDepth 8192 in
theorem r132384 : state 132384 = (12359,775822426) := link 96 r132288 (by decide)
set_option maxRecDepth 8192 in
theorem r132480 : state 132480 = (12365,776617004) := link 96 r132384 (by decide)
set_option maxRecDepth 8192 in
theorem r132576 : state 132576 = (12374,777809705) := link 96 r132480 (by decide)
set_option maxRecDepth 8192 in
theorem r132672 : state 132672 = (12384,779135997) := link 96 r132576 (by decide)
set_option maxRecDepth 8192 in
theorem r132768 : state 132768 = (12397,780861420) := link 96 r132672 (by decide)
set_option maxRecDepth 8192 in
theorem r132864 : state 132864 = (12403,781658500) := link 96 r132768 (by decide)
set_option maxRecDepth 8192 in
theorem r132960 : state 132960 = (12410,782588969) := link 96 r132864 (by decide)
set_option maxRecDepth 8192 in
theorem r133056 : state 133056 = (12418,783652993) := link 96 r132960 (by decide)
set_option maxRecDepth 8192 in
theorem r133152 : state 133152 = (12426,784717769) := link 96 r133056 (by decide)
set_option maxRecDepth 8192 in
theorem r133248 : state 133248 = (12434,785783273) := link 96 r133152 (by decide)
set_option maxRecDepth 8192 in
theorem r133344 : state 133344 = (12445,787249504) := link 96 r133248 (by decide)
set_option maxRecDepth 8192 in
theorem r133440 : state 133440 = (12453,788316620) := link 96 r133344 (by decide)
set_option maxRecDepth 8192 in
theorem r133536 : state 133536 = (12459,789117510) := link 96 r133440 (by decide)
set_option maxRecDepth 8192 in
theorem r133632 : state 133632 = (12466,790052535) := link 96 r133536 (by decide)
set_option maxRecDepth 8192 in
theorem r133728 : state 133728 = (12477,791523064) := link 96 r133632 (by decide)
set_option maxRecDepth 8192 in
theorem r133824 : state 133824 = (12483,792325772) := link 96 r133728 (by decide)
set_option maxRecDepth 8192 in
theorem r133920 : state 133920 = (12489,793128968) := link 96 r133824 (by decide)
set_option maxRecDepth 8192 in
theorem r134016 : state 134016 = (12496,794066799) := link 96 r133920 (by decide)
set_option maxRecDepth 8192 in
theorem r134112 : state 134112 = (12506,795407457) := link 96 r134016 (by decide)
set_option maxRecDepth 8192 in
theorem r134208 : state 134208 = (12513,796346646) := link 96 r134112 (by decide)
set_option maxRecDepth 8192 in
theorem r134304 : state 134304 = (12523,797689208) := link 96 r134208 (by decide)
set_option maxRecDepth 8192 in
theorem r134400 : state 134400 = (12533,799032762) := link 96 r134304 (by decide)
set_option maxRecDepth 8192 in
theorem r134496 : state 134496 = (12539,799839420) := link 96 r134400 (by decide)
set_option maxRecDepth 8192 in
theorem r134592 : state 134592 = (12545,800646702) := link 96 r134496 (by decide)
set_option maxRecDepth 8192 in
theorem r134688 : state 134688 = (12553,801723850) := link 96 r134592 (by decide)
set_option maxRecDepth 8192 in
theorem r134784 : state 134784 = (12559,802532258) := link 96 r134688 (by decide)
set_option maxRecDepth 8192 in
theorem r134880 : state 134880 = (12567,803610978) := link 96 r134784 (by decide)
set_option maxRecDepth 8192 in
theorem r134976 : state 134976 = (12574,804555433) := link 96 r134880 (by decide)
set_option maxRecDepth 8192 in
theorem r135072 : state 135072 = (12583,805770644) := link 96 r134976 (by decide)
set_option maxRecDepth 8192 in
theorem r135168 : state 135168 = (12589,806581312) := link 96 r135072 (by decide)
set_option maxRecDepth 8192 in
theorem r135264 : state 135264 = (12598,807798195) := link 96 r135168 (by decide)
set_option maxRecDepth 8192 in
theorem r135360 : state 135360 = (12608,809151305) := link 96 r135264 (by decide)
set_option maxRecDepth 8192 in
theorem r135456 : state 135456 = (12617,810370004) := link 96 r135360 (by decide)
set_option maxRecDepth 8192 in
theorem r135552 : state 135552 = (12625,811453884) := link 96 r135456 (by decide)
set_option maxRecDepth 8192 in
theorem r135648 : state 135648 = (12638,813216721) := link 96 r135552 (by decide)
set_option maxRecDepth 8192 in
theorem r135744 : state 135744 = (12648,814573741) := link 96 r135648 (by decide)
set_option maxRecDepth 8192 in
theorem r135840 : state 135840 = (12653,815252694) := link 96 r135744 (by decide)
set_option maxRecDepth 8192 in
theorem r135936 : state 135936 = (12662,816475677) := link 96 r135840 (by decide)
set_option maxRecDepth 8192 in
theorem r136032 : state 136032 = (12667,817155610) := link 96 r135936 (by decide)
set_option maxRecDepth 8192 in
theorem r136128 : state 136128 = (12675,818244182) := link 96 r136032 (by decide)
set_option maxRecDepth 8192 in
theorem r136224 : state 136224 = (12684,819469823) := link 96 r136128 (by decide)
set_option maxRecDepth 8192 in
theorem r136320 : state 136320 = (12692,820560049) := link 96 r136224 (by decide)
set_option maxRecDepth 8192 in
theorem r136416 : state 136416 = (12704,822196445) := link 96 r136320 (by decide)
set_option maxRecDepth 8192 in
theorem r136512 : state 136512 = (12715,823697522) := link 96 r136416 (by decide)
set_option maxRecDepth 8192 in
theorem r136608 : state 136608 = (12726,825199663) := link 96 r136512 (by decide)
set_option maxRecDepth 8192 in
theorem r136704 : state 136704 = (12732,826019625) := link 96 r136608 (by decide)
set_option maxRecDepth 8192 in
theorem r136800 : state 136800 = (12741,827250294) := link 96 r136704 (by decide)
set_option maxRecDepth 8192 in
theorem r136896 : state 136896 = (12750,828481979) := link 96 r136800 (by decide)
set_option maxRecDepth 8192 in
theorem r136992 : state 136992 = (12759,829714612) := link 96 r136896 (by decide)
set_option maxRecDepth 8192 in
theorem r137088 : state 137088 = (12764,830399797) := link 96 r136992 (by decide)
set_option maxRecDepth 8192 in
theorem r137184 : state 137184 = (12773,831634056) := link 96 r137088 (by decide)
set_option maxRecDepth 8192 in
theorem r137280 : state 137280 = (12782,832869115) := link 96 r137184 (by decide)
set_option maxRecDepth 8192 in
theorem r137376 : state 137376 = (12790,833967863) := link 96 r137280 (by decide)
set_option maxRecDepth 8192 in
theorem r137472 : state 137472 = (12799,835204618) := link 96 r137376 (by decide)
set_option maxRecDepth 8192 in
theorem r137568 : state 137568 = (12806,836167199) := link 96 r137472 (by decide)
set_option maxRecDepth 8192 in
theorem r137664 : state 137664 = (12815,837405756) := link 96 r137568 (by decide)
set_option maxRecDepth 8192 in
theorem r137760 : state 137760 = (12821,838232078) := link 96 r137664 (by decide)
set_option maxRecDepth 8192 in
theorem r137856 : state 137856 = (12828,839196727) := link 96 r137760 (by decide)
set_option maxRecDepth 8192 in
theorem r137952 : state 137952 = (12837,840437904) := link 96 r137856 (by decide)
set_option maxRecDepth 8192 in
theorem r138048 : state 138048 = (12843,841265884) := link 96 r137952 (by decide)
set_option maxRecDepth 8192 in
theorem r138144 : state 138144 = (12853,842646826) := link 96 r138048 (by decide)
set_option maxRecDepth 8192 in
theorem r138240 : state 138240 = (12861,843752342) := link 96 r138144 (by decide)
set_option maxRecDepth 8192 in
theorem r138336 : state 138336 = (12869,844858606) := link 96 r138240 (by decide)
set_option maxRecDepth 8192 in
theorem r138432 : state 138432 = (12878,846104063) := link 96 r138336 (by decide)
set_option maxRecDepth 8192 in
theorem r138518 : state 138518 = (12887,847350344) := link 86 r138432 (by decide)
set_option maxRecDepth 8192 in
theorem r138528 : state 138528 = (12887,847350344) := link 10 r138518 (by decide)
set_option maxRecDepth 8192 in
theorem r138624 : state 138624 = (12897,848736114) := link 96 r138528 (by decide)
set_option maxRecDepth 8192 in
theorem r138720 : state 138720 = (12904,849706691) := link 96 r138624 (by decide)
set_option maxRecDepth 8192 in
theorem r138816 : state 138816 = (12911,850678040) := link 96 r138720 (by decide)
set_option maxRecDepth 8192 in
theorem r138912 : state 138912 = (12920,851927827) := link 96 r138816 (by decide)
set_option maxRecDepth 8192 in
theorem r139008 : state 139008 = (12926,852761507) := link 96 r138912 (by decide)
set_option maxRecDepth 8192 in
theorem r139104 : state 139104 = (12931,853456798) := link 96 r139008 (by decide)
set_option maxRecDepth 8192 in
theorem r139200 : state 139200 = (12939,854570016) := link 96 r139104 (by decide)
set_option maxRecDepth 8192 in
theorem r139296 : state 139296 = (12944,855266289) := link 96 r139200 (by decide)
set_option maxRecDepth 8192 in
theorem r139392 : state 139392 = (12956,856938311) := link 96 r139296 (by decide)
set_option maxRecDepth 8192 in
theorem r139488 : state 139488 = (12966,858332687) := link 96 r139392 (by decide)
set_option maxRecDepth 8192 in
theorem r139584 : state 139584 = (12972,859169847) := link 96 r139488 (by decide)
set_option maxRecDepth 8192 in
theorem r139680 : state 139680 = (12980,860286803) := link 96 r139584 (by decide)
set_option maxRecDepth 8192 in
theorem r139776 : state 139776 = (12990,861684041) := link 96 r139680 (by decide)
set_option maxRecDepth 8192 in
theorem r139872 : state 139872 = (12997,862662842) := link 96 r139776 (by decide)
set_option maxRecDepth 8192 in
theorem r139968 : state 139968 = (13005,863782194) := link 96 r139872 (by decide)
set_option maxRecDepth 8192 in
theorem r140064 : state 140064 = (13013,864902240) := link 96 r139968 (by decide)
set_option maxRecDepth 8192 in
theorem r140160 : state 140160 = (13019,865742916) := link 96 r140064 (by decide)
set_option maxRecDepth 8192 in
theorem r140256 : state 140256 = (13029,867144960) := link 96 r140160 (by decide)
set_option maxRecDepth 8192 in
theorem r140352 : state 140352 = (13038,868407731) := link 96 r140256 (by decide)
set_option maxRecDepth 8192 in
theorem r140448 : state 140448 = (13047,869671396) := link 96 r140352 (by decide)
set_option maxRecDepth 8192 in
theorem r140544 : state 140544 = (13054,870654829) := link 96 r140448 (by decide)
set_option maxRecDepth 8192 in
theorem r140640 : state 140640 = (13065,872201392) := link 96 r140544 (by decide)
set_option maxRecDepth 8192 in
theorem r140736 : state 140736 = (13074,873467621) := link 96 r140640 (by decide)
set_option maxRecDepth 8192 in
theorem r140832 : state 140832 = (13083,874734702) := link 96 r140736 (by decide)
set_option maxRecDepth 8192 in
theorem r140928 : state 140928 = (13092,876002567) := link 96 r140832 (by decide)
set_option maxRecDepth 8192 in
theorem r141024 : state 141024 = (13098,876848407) := link 96 r140928 (by decide)
set_option maxRecDepth 8192 in
theorem r141120 : state 141120 = (13105,877835936) := link 96 r141024 (by decide)
set_option maxRecDepth 8192 in
theorem r141216 : state 141216 = (13113,878965274) := link 96 r141120 (by decide)
set_option maxRecDepth 8192 in
theorem r141312 : state 141312 = (13125,880660460) := link 96 r141216 (by decide)
set_option maxRecDepth 8192 in
theorem r141408 : state 141408 = (13131,881508662) := link 96 r141312 (by decide)
set_option maxRecDepth 8192 in
theorem r141504 : state 141504 = (13138,882498895) := link 96 r141408 (by decide)
set_option maxRecDepth 8192 in
theorem r141600 : state 141600 = (13144,883348121) := link 96 r141504 (by decide)
set_option maxRecDepth 8192 in
theorem r141696 : state 141696 = (13157,885189528) := link 96 r141600 (by decide)
set_option maxRecDepth 8192 in
theorem r141792 : state 141792 = (13166,886465161) := link 96 r141696 (by decide)
set_option maxRecDepth 8192 in
theorem r141888 : state 141888 = (13175,887741668) := link 96 r141792 (by decide)
set_option maxRecDepth 8192 in
theorem r141984 : state 141984 = (13183,888877192) := link 96 r141888 (by decide)
set_option maxRecDepth 8192 in
theorem r142080 : state 142080 = (13192,890155513) := link 96 r141984 (by decide)
set_option maxRecDepth 8192 in
theorem r142176 : state 142176 = (13200,891292579) := link 96 r142080 (by decide)
set_option maxRecDepth 8192 in
theorem r142272 : state 142272 = (13209,892572534) := link 96 r142176 (by decide)
set_option maxRecDepth 8192 in
theorem r142368 : state 142368 = (13213,893141834) := link 96 r142272 (by decide)
set_option maxRecDepth 8192 in
theorem r142464 : state 142464 = (13221,894281112) := link 96 r142368 (by decide)
set_option maxRecDepth 8192 in
theorem r142560 : state 142560 = (13229,895421350) := link 96 r142464 (by decide)
set_option maxRecDepth 8192 in
theorem r142656 : state 142656 = (13237,896562106) := link 96 r142560 (by decide)
set_option maxRecDepth 8192 in
theorem r142752 : state 142752 = (13243,897418276) := link 96 r142656 (by decide)
set_option maxRecDepth 8192 in
theorem r142848 : state 142848 = (13252,898703427) := link 96 r142752 (by decide)
set_option maxRecDepth 8192 in
theorem r142944 : state 142944 = (13259,899703684) := link 96 r142848 (by decide)
set_option maxRecDepth 8192 in
theorem r143040 : state 143040 = (13266,900704491) := link 96 r142944 (by decide)
set_option maxRecDepth 8192 in
theorem r143136 : state 143136 = (13272,901563031) := link 96 r143040 (by decide)
set_option maxRecDepth 8192 in
theorem r143232 : state 143232 = (13277,902278842) := link 96 r143136 (by decide)
set_option maxRecDepth 8192 in
theorem r143328 : state 143328 = (13286,903568213) := link 96 r143232 (by decide)
set_option maxRecDepth 8192 in
theorem r143424 : state 143424 = (13293,904571852) := link 96 r143328 (by decide)
set_option maxRecDepth 8192 in
theorem r143520 : state 143520 = (13304,906150217) := link 96 r143424 (by decide)
set_option maxRecDepth 8192 in
theorem r143616 : state 143616 = (13312,907298743) := link 96 r143520 (by decide)
set_option maxRecDepth 8192 in
theorem r143712 : state 143712 = (13321,908591736) := link 96 r143616 (by decide)
set_option maxRecDepth 8192 in
theorem r143808 : state 143808 = (13328,909598101) := link 96 r143712 (by decide)
set_option maxRecDepth 8192 in
theorem r143904 : state 143904 = (13336,910748859) := link 96 r143808 (by decide)
set_option maxRecDepth 8192 in
theorem r144000 : state 144000 = (13343,911756596) := link 96 r143904 (by decide)
set_option maxRecDepth 8192 in
theorem r144096 : state 144096 = (13349,912620882) := link 96 r144000 (by decide)
set_option maxRecDepth 8192 in
theorem r144192 : state 144192 = (13356,913629957) := link 96 r144096 (by decide)
set_option maxRecDepth 8192 in
theorem r144288 : state 144288 = (13363,914639654) := link 96 r144192 (by decide)
set_option maxRecDepth 8192 in
theorem r144384 : state 144384 = (13372,915938635) := link 96 r144288 (by decide)
set_option maxRecDepth 8192 in
theorem r144480 : state 144480 = (13380,917094121) := link 96 r144384 (by decide)
set_option maxRecDepth 8192 in
theorem r144576 : state 144576 = (13387,918105822) := link 96 r144480 (by decide)
set_option maxRecDepth 8192 in
theorem r144672 : state 144672 = (13396,919407401) := link 96 r144576 (by decide)
set_option maxRecDepth 8192 in
theorem r144768 : state 144768 = (13404,920565269) := link 96 r144672 (by decide)
set_option maxRecDepth 8192 in
theorem r144864 : state 144864 = (13411,921578944) := link 96 r144768 (by decide)
set_option maxRecDepth 8192 in
theorem r144960 : state 144960 = (13418,922593291) := link 96 r144864 (by decide)
set_option maxRecDepth 8192 in
theorem r145056 : state 145056 = (13428,924043323) := link 96 r144960 (by decide)
set_option maxRecDepth 8192 in
theorem r145152 : state 145152 = (13435,925059048) := link 96 r145056 (by decide)
set_option maxRecDepth 8192 in
theorem r145248 : state 145248 = (13440,925785057) := link 96 r145152 (by decide)
set_option maxRecDepth 8192 in
theorem r145268 : state 145268 = (13443,926220836) := link 20 r145248 (by decide)
theorem covered1 : Covered 1 := extend covered_zero (entry r2 r6 (by norm_num) (by decide) (by decide) (by decide))
theorem covered2 : Covered 2 := extend covered1 (entry r3 r30 (by norm_num) (by decide) (by decide) (by decide))
theorem covered3 : Covered 3 := extend covered2 (entry r5 r6 (by norm_num) (by decide) (by decide) (by decide))
theorem covered4 : Covered 4 := extend covered3 (entry r7 r12 (by norm_num) (by decide) (by decide) (by decide))
theorem covered5 : Covered 5 := extend covered4 (entry r11 r20 (by norm_num) (by decide) (by decide) (by decide))
theorem covered6 : Covered 6 := extend covered5 (entry r13 r228 (by norm_num) (by decide) (by decide) (by decide))
theorem covered7 : Covered 7 := extend covered6 (entry r17 r42 (by norm_num) (by decide) (by decide) (by decide))
theorem covered8 : Covered 8 := extend covered7 (entry r19 r84 (by norm_num) (by decide) (by decide) (by decide))
theorem covered9 : Covered 9 := extend covered8 (entry r23 r84 (by norm_num) (by decide) (by decide) (by decide))
theorem covered10 : Covered 10 := extend covered9 (entry r29 r18 (by norm_num) (by decide) (by decide) (by decide))
theorem covered11 : Covered 11 := extend covered10 (entry r31 r168 (by norm_num) (by decide) (by decide) (by decide))
theorem covered12 : Covered 12 := extend covered11 (entry r37 r110 (by norm_num) (by decide) (by decide) (by decide))
theorem covered13 : Covered 13 := extend covered12 (entry r41 r48 (by norm_num) (by decide) (by decide) (by decide))
theorem covered14 : Covered 14 := extend covered13 (entry r43 r30 (by norm_num) (by decide) (by decide) (by decide))
theorem covered15 : Covered 15 := extend covered14 (entry r47 r168 (by norm_num) (by decide) (by decide) (by decide))
theorem covered16 : Covered 16 := extend covered15 (entry r53 r98 (by norm_num) (by decide) (by decide) (by decide))
theorem covered17 : Covered 17 := extend covered16 (entry r59 r114 (by norm_num) (by decide) (by decide) (by decide))
theorem covered18 : Covered 18 := extend covered17 (entry r61 r878 (by norm_num) (by decide) (by decide) (by decide))
theorem covered19 : Covered 19 := extend covered18 (entry r67 r164 (by norm_num) (by decide) (by decide) (by decide))
theorem covered20 : Covered 20 := extend covered19 (entry r71 r68 (by norm_num) (by decide) (by decide) (by decide))
theorem covered21 : Covered 21 := extend covered20 (entry r73 r798 (by norm_num) (by decide) (by decide) (by decide))
theorem covered22 : Covered 22 := extend covered21 (entry r79 r104 (by norm_num) (by decide) (by decide) (by decide))
theorem covered23 : Covered 23 := extend covered22 (entry r83 r1034 (by norm_num) (by decide) (by decide) (by decide))
theorem covered24 : Covered 24 := extend covered23 (entry r89 r74 (by norm_num) (by decide) (by decide) (by decide))
theorem covered25 : Covered 25 := extend covered24 (entry r97 r1874 (by norm_num) (by decide) (by decide) (by decide))
theorem covered26 : Covered 26 := extend covered25 (entry r101 r2918 (by norm_num) (by decide) (by decide) (by decide))
theorem covered27 : Covered 27 := extend covered26 (entry r103 r1512 (by norm_num) (by decide) (by decide) (by decide))
theorem covered28 : Covered 28 := extend covered27 (entry r107 r90 (by norm_num) (by decide) (by decide) (by decide))
theorem covered29 : Covered 29 := extend covered28 (entry r109 r492 (by norm_num) (by decide) (by decide) (by decide))
theorem covered30 : Covered 30 := extend covered29 (entry r113 r80 (by norm_num) (by decide) (by decide) (by decide))
theorem covered31 : Covered 31 := extend covered30 (entry r127 r54 (by norm_num) (by decide) (by decide) (by decide))
theorem covered32 : Covered 32 := extend covered31 (entry r131 r1032 (by norm_num) (by decide) (by decide) (by decide))
theorem covered33 : Covered 33 := extend covered32 (entry r137 r6680 (by norm_num) (by decide) (by decide) (by decide))
theorem covered34 : Covered 34 := extend covered33 (entry r139 r1454 (by norm_num) (by decide) (by decide) (by decide))
theorem covered35 : Covered 35 := extend covered34 (entry r149 r824 (by norm_num) (by decide) (by decide) (by decide))
theorem covered36 : Covered 36 := extend covered35 (entry r151 r810 (by norm_num) (by decide) (by decide) (by decide))
theorem covered37 : Covered 37 := extend covered36 (entry r157 r1304 (by norm_num) (by decide) (by decide) (by decide))
theorem covered38 : Covered 38 := extend covered37 (entry r163 r7014 (by norm_num) (by decide) (by decide) (by decide))
theorem covered39 : Covered 39 := extend covered38 (entry r167 r62 (by norm_num) (by decide) (by decide) (by decide))
theorem covered40 : Covered 40 := extend covered39 (entry r173 r758 (by norm_num) (by decide) (by decide) (by decide))
theorem covered41 : Covered 41 := extend covered40 (entry r179 r824 (by norm_num) (by decide) (by decide) (by decide))
theorem covered42 : Covered 42 := extend covered41 (entry r181 r2054 (by norm_num) (by decide) (by decide) (by decide))
theorem covered43 : Covered 43 := extend covered42 (entry r191 r350 (by norm_num) (by decide) (by decide) (by decide))
theorem covered44 : Covered 44 := extend covered43 (entry r193 r272 (by norm_num) (by decide) (by decide) (by decide))
theorem covered45 : Covered 45 := extend covered44 (entry r197 r1934 (by norm_num) (by decide) (by decide) (by decide))
theorem covered46 : Covered 46 := extend covered45 (entry r199 r3990 (by norm_num) (by decide) (by decide) (by decide))
theorem covered47 : Covered 47 := extend covered46 (entry r211 r1490 (by norm_num) (by decide) (by decide) (by decide))
theorem covered48 : Covered 48 := extend covered47 (entry r223 r1292 (by norm_num) (by decide) (by decide) (by decide))
theorem covered49 : Covered 49 := extend covered48 (entry r227 r1448 (by norm_num) (by decide) (by decide) (by decide))
theorem covered50 : Covered 50 := extend covered49 (entry r229 r270 (by norm_num) (by decide) (by decide) (by decide))
theorem covered51 : Covered 51 := extend covered50 (entry r233 r1382 (by norm_num) (by decide) (by decide) (by decide))
theorem covered52 : Covered 52 := extend covered51 (entry r239 r1742 (by norm_num) (by decide) (by decide) (by decide))
theorem covered53 : Covered 53 := extend covered52 (entry r241 r1182 (by norm_num) (by decide) (by decide) (by decide))
theorem covered54 : Covered 54 := extend covered53 (entry r251 r3908 (by norm_num) (by decide) (by decide) (by decide))
theorem covered55 : Covered 55 := extend covered54 (entry r257 r830 (by norm_num) (by decide) (by decide) (by decide))
theorem covered56 : Covered 56 := extend covered55 (entry r263 r5438 (by norm_num) (by decide) (by decide) (by decide))
theorem covered57 : Covered 57 := extend covered56 (entry r269 r642 (by norm_num) (by decide) (by decide) (by decide))
theorem covered58 : Covered 58 := extend covered57 (entry r271 r1098 (by norm_num) (by decide) (by decide) (by decide))
theorem covered59 : Covered 59 := extend covered58 (entry r277 r464 (by norm_num) (by decide) (by decide) (by decide))
theorem covered60 : Covered 60 := extend covered59 (entry r281 r354 (by norm_num) (by decide) (by decide) (by decide))
theorem covered61 : Covered 61 := extend covered60 (entry r283 r998 (by norm_num) (by decide) (by decide) (by decide))
theorem covered62 : Covered 62 := extend covered61 (entry r293 r3218 (by norm_num) (by decide) (by decide) (by decide))
theorem covered63 : Covered 63 := extend covered62 (entry r307 r284 (by norm_num) (by decide) (by decide) (by decide))
theorem covered64 : Covered 64 := extend covered63 (entry r311 r3210 (by norm_num) (by decide) (by decide) (by decide))
theorem covered65 : Covered 65 := extend covered64 (entry r313 r1194 (by norm_num) (by decide) (by decide) (by decide))
theorem covered66 : Covered 66 := extend covered65 (entry r317 r212 (by norm_num) (by decide) (by decide) (by decide))
theorem covered67 : Covered 67 := extend covered66 (entry r331 r294 (by norm_num) (by decide) (by decide) (by decide))
theorem covered68 : Covered 68 := extend covered67 (entry r337 r810 (by norm_num) (by decide) (by decide) (by decide))
theorem covered69 : Covered 69 := extend covered68 (entry r347 r4298 (by norm_num) (by decide) (by decide) (by decide))
theorem covered70 : Covered 70 := extend covered69 (entry r349 r3710 (by norm_num) (by decide) (by decide) (by decide))
theorem covered71 : Covered 71 := extend covered70 (entry r353 r4664 (by norm_num) (by decide) (by decide) (by decide))
theorem covered72 : Covered 72 := extend covered71 (entry r359 r1694 (by norm_num) (by decide) (by decide) (by decide))
theorem covered73 : Covered 73 := extend covered72 (entry r367 r2400 (by norm_num) (by decide) (by decide) (by decide))
theorem covered74 : Covered 74 := extend covered73 (entry r373 r462 (by norm_num) (by decide) (by decide) (by decide))
theorem covered75 : Covered 75 := extend covered74 (entry r379 r332 (by norm_num) (by decide) (by decide) (by decide))
theorem covered76 : Covered 76 := extend covered75 (entry r383 r182 (by norm_num) (by decide) (by decide) (by decide))
theorem covered77 : Covered 77 := extend covered76 (entry r389 r8748 (by norm_num) (by decide) (by decide) (by decide))
theorem covered78 : Covered 78 := extend covered77 (entry r397 r384 (by norm_num) (by decide) (by decide) (by decide))
theorem covered79 : Covered 79 := extend covered78 (entry r401 r6842 (by norm_num) (by decide) (by decide) (by decide))
theorem covered80 : Covered 80 := extend covered79 (entry r409 r1260 (by norm_num) (by decide) (by decide) (by decide))
theorem covered81 : Covered 81 := extend covered80 (entry r419 r9312 (by norm_num) (by decide) (by decide) (by decide))
theorem covered82 : Covered 82 := extend covered81 (entry r421 r440 (by norm_num) (by decide) (by decide) (by decide))
theorem covered83 : Covered 83 := extend covered82 (entry r431 r6884 (by norm_num) (by decide) (by decide) (by decide))
theorem covered84 : Covered 84 := extend covered83 (entry r433 r1182 (by norm_num) (by decide) (by decide) (by decide))
theorem covered85 : Covered 85 := extend covered84 (entry r439 r1290 (by norm_num) (by decide) (by decide) (by decide))
theorem covered86 : Covered 86 := extend covered85 (entry r443 r702 (by norm_num) (by decide) (by decide) (by decide))
theorem covered87 : Covered 87 := extend covered86 (entry r449 r572 (by norm_num) (by decide) (by decide) (by decide))
theorem covered88 : Covered 88 := extend covered87 (entry r457 r108 (by norm_num) (by decide) (by decide) (by decide))
theorem covered89 : Covered 89 := extend covered88 (entry r461 r1628 (by norm_num) (by decide) (by decide) (by decide))
theorem covered90 : Covered 90 := extend covered89 (entry r463 r3990 (by norm_num) (by decide) (by decide) (by decide))
theorem covered91 : Covered 91 := extend covered90 (entry r467 r7640 (by norm_num) (by decide) (by decide) (by decide))
theorem covered92 : Covered 92 := extend covered91 (entry r479 r348 (by norm_num) (by decide) (by decide) (by decide))
theorem covered93 : Covered 93 := extend covered92 (entry r487 r7482 (by norm_num) (by decide) (by decide) (by decide))
theorem covered94 : Covered 94 := extend covered93 (entry r491 r5982 (by norm_num) (by decide) (by decide) (by decide))
theorem covered95 : Covered 95 := extend covered94 (entry r499 r432 (by norm_num) (by decide) (by decide) (by decide))
theorem covered96 : Covered 96 := extend covered95 (entry r503 r10338 (by norm_num) (by decide) (by decide) (by decide))
theorem covered97 : Covered 97 := extend covered96 (entry r509 r12348 (by norm_num) (by decide) (by decide) (by decide))
theorem covered98 : Covered 98 := extend covered97 (entry r521 r1668 (by norm_num) (by decide) (by decide) (by decide))
theorem covered99 : Covered 99 := extend covered98 (entry r523 r1722 (by norm_num) (by decide) (by decide) (by decide))
theorem covered100 : Covered 100 := extend covered99 (entry r541 r1218 (by norm_num) (by decide) (by decide) (by decide))
theorem covered101 : Covered 101 := extend covered100 (entry r547 r8388 (by norm_num) (by decide) (by decide) (by decide))
theorem covered102 : Covered 102 := extend covered101 (entry r557 r1292 (by norm_num) (by decide) (by decide) (by decide))
theorem covered103 : Covered 103 := extend covered102 (entry r563 r10668 (by norm_num) (by decide) (by decide) (by decide))
theorem covered104 : Covered 104 := extend covered103 (entry r569 r150 (by norm_num) (by decide) (by decide) (by decide))
theorem covered105 : Covered 105 := extend covered104 (entry r571 r1694 (by norm_num) (by decide) (by decide) (by decide))
theorem covered106 : Covered 106 := extend covered105 (entry r577 r13164 (by norm_num) (by decide) (by decide) (by decide))
theorem covered107 : Covered 107 := extend covered106 (entry r587 r1700 (by norm_num) (by decide) (by decide) (by decide))
theorem covered108 : Covered 108 := extend covered107 (entry r593 r1052 (by norm_num) (by decide) (by decide) (by decide))
theorem covered109 : Covered 109 := extend covered108 (entry r599 r3122 (by norm_num) (by decide) (by decide) (by decide))
theorem covered110 : Covered 110 := extend covered109 (entry r601 r4862 (by norm_num) (by decide) (by decide) (by decide))
theorem covered111 : Covered 111 := extend covered110 (entry r607 r4862 (by norm_num) (by decide) (by decide) (by decide))
theorem covered112 : Covered 112 := extend covered111 (entry r613 r308 (by norm_num) (by decide) (by decide) (by decide))
theorem covered113 : Covered 113 := extend covered112 (entry r617 r132 (by norm_num) (by decide) (by decide) (by decide))
theorem covered114 : Covered 114 := extend covered113 (entry r619 r3314 (by norm_num) (by decide) (by decide) (by decide))
theorem covered115 : Covered 115 := extend covered114 (entry r631 r1040 (by norm_num) (by decide) (by decide) (by decide))
theorem covered116 : Covered 116 := extend covered115 (entry r641 r1230 (by norm_num) (by decide) (by decide) (by decide))
theorem covered117 : Covered 117 := extend covered116 (entry r643 r22640 (by norm_num) (by decide) (by decide) (by decide))
theorem covered118 : Covered 118 := extend covered117 (entry r647 r28412 (by norm_num) (by decide) (by decide) (by decide))
theorem covered119 : Covered 119 := extend covered118 (entry r653 r9372 (by norm_num) (by decide) (by decide) (by decide))
theorem covered120 : Covered 120 := extend covered119 (entry r659 r644 (by norm_num) (by decide) (by decide) (by decide))
theorem covered121 : Covered 121 := extend covered120 (entry r661 r10260 (by norm_num) (by decide) (by decide) (by decide))
theorem covered122 : Covered 122 := extend covered121 (entry r673 r500 (by norm_num) (by decide) (by decide) (by decide))
theorem covered123 : Covered 123 := extend covered122 (entry r677 r4988 (by norm_num) (by decide) (by decide) (by decide))
theorem covered124 : Covered 124 := extend covered123 (entry r683 r992 (by norm_num) (by decide) (by decide) (by decide))
theorem covered125 : Covered 125 := extend covered124 (entry r691 r5802 (by norm_num) (by decide) (by decide) (by decide))
theorem covered126 : Covered 126 := extend covered125 (entry r701 r8292 (by norm_num) (by decide) (by decide) (by decide))
theorem covered127 : Covered 127 := extend covered126 (entry r709 r140 (by norm_num) (by decide) (by decide) (by decide))
theorem covered128 : Covered 128 := extend covered127 (entry r719 r3572 (by norm_num) (by decide) (by decide) (by decide))
theorem covered129 : Covered 129 := extend covered128 (entry r727 r1914 (by norm_num) (by decide) (by decide) (by decide))
theorem covered130 : Covered 130 := extend covered129 (entry r733 r1302 (by norm_num) (by decide) (by decide) (by decide))
theorem covered131 : Covered 131 := extend covered130 (entry r739 r1238 (by norm_num) (by decide) (by decide) (by decide))
theorem covered132 : Covered 132 := extend covered131 (entry r743 r12410 (by norm_num) (by decide) (by decide) (by decide))
theorem covered133 : Covered 133 := extend covered132 (entry r751 r942 (by norm_num) (by decide) (by decide) (by decide))
theorem covered134 : Covered 134 := extend covered133 (entry r757 r8444 (by norm_num) (by decide) (by decide) (by decide))
theorem covered135 : Covered 135 := extend covered134 (entry r761 r22134 (by norm_num) (by decide) (by decide) (by decide))
theorem covered136 : Covered 136 := extend covered135 (entry r769 r11070 (by norm_num) (by decide) (by decide) (by decide))
theorem covered137 : Covered 137 := extend covered136 (entry r773 r1748 (by norm_num) (by decide) (by decide) (by decide))
theorem covered138 : Covered 138 := extend covered137 (entry r787 r2550 (by norm_num) (by decide) (by decide) (by decide))
theorem covered139 : Covered 139 := extend covered138 (entry r797 r6218 (by norm_num) (by decide) (by decide) (by decide))
theorem covered140 : Covered 140 := extend covered139 (entry r809 r152 (by norm_num) (by decide) (by decide) (by decide))
theorem covered141 : Covered 141 := extend covered140 (entry r811 r972 (by norm_num) (by decide) (by decide) (by decide))
theorem covered142 : Covered 142 := extend covered141 (entry r821 r2340 (by norm_num) (by decide) (by decide) (by decide))
theorem covered143 : Covered 143 := extend covered142 (entry r823 r444 (by norm_num) (by decide) (by decide) (by decide))
theorem covered144 : Covered 144 := extend covered143 (entry r827 r2684 (by norm_num) (by decide) (by decide) (by decide))
theorem covered145 : Covered 145 := extend covered144 (entry r829 r12548 (by norm_num) (by decide) (by decide) (by decide))
theorem covered146 : Covered 146 := extend covered145 (entry r839 r1224 (by norm_num) (by decide) (by decide) (by decide))
theorem covered147 : Covered 147 := extend covered146 (entry r853 r6600 (by norm_num) (by decide) (by decide) (by decide))
theorem covered148 : Covered 148 := extend covered147 (entry r857 r15332 (by norm_num) (by decide) (by decide) (by decide))
theorem covered149 : Covered 149 := extend covered148 (entry r859 r4052 (by norm_num) (by decide) (by decide) (by decide))
theorem covered150 : Covered 150 := extend covered149 (entry r863 r3348 (by norm_num) (by decide) (by decide) (by decide))
theorem covered151 : Covered 151 := extend covered150 (entry r877 r6692 (by norm_num) (by decide) (by decide) (by decide))
theorem covered152 : Covered 152 := extend covered151 (entry r881 r5022 (by norm_num) (by decide) (by decide) (by decide))
theorem covered153 : Covered 153 := extend covered152 (entry r883 r12548 (by norm_num) (by decide) (by decide) (by decide))
theorem covered154 : Covered 154 := extend covered153 (entry r887 r14304 (by norm_num) (by decide) (by decide) (by decide))
theorem covered155 : Covered 155 := extend covered154 (entry r907 r9152 (by norm_num) (by decide) (by decide) (by decide))
theorem covered156 : Covered 156 := extend covered155 (entry r911 r23118 (by norm_num) (by decide) (by decide) (by decide))
theorem covered157 : Covered 157 := extend covered156 (entry r919 r15602 (by norm_num) (by decide) (by decide) (by decide))
theorem covered158 : Covered 158 := extend covered157 (entry r929 r7938 (by norm_num) (by decide) (by decide) (by decide))
theorem covered159 : Covered 159 := extend covered158 (entry r937 r28230 (by norm_num) (by decide) (by decide) (by decide))
theorem covered160 : Covered 160 := extend covered159 (entry r941 r3734 (by norm_num) (by decide) (by decide) (by decide))
theorem covered161 : Covered 161 := extend covered160 (entry r947 r6198 (by norm_num) (by decide) (by decide) (by decide))
theorem covered162 : Covered 162 := extend covered161 (entry r953 r3300 (by norm_num) (by decide) (by decide) (by decide))
theorem covered163 : Covered 163 := extend covered162 (entry r967 r11940 (by norm_num) (by decide) (by decide) (by decide))
theorem covered164 : Covered 164 := extend covered163 (entry r971 r23132 (by norm_num) (by decide) (by decide) (by decide))
theorem covered165 : Covered 165 := extend covered164 (entry r977 r13034 (by norm_num) (by decide) (by decide) (by decide))
theorem covered166 : Covered 166 := extend covered165 (entry r983 r524 (by norm_num) (by decide) (by decide) (by decide))
theorem covered167 : Covered 167 := extend covered166 (entry r991 r1034 (by norm_num) (by decide) (by decide) (by decide))
theorem covered168 : Covered 168 := extend covered167 (entry r997 r21024 (by norm_num) (by decide) (by decide) (by decide))
theorem covered169 : Covered 169 := extend covered168 (entry r1009 r40094 (by norm_num) (by decide) (by decide) (by decide))
theorem covered170 : Covered 170 := extend covered169 (entry r1013 r7790 (by norm_num) (by decide) (by decide) (by decide))
theorem covered171 : Covered 171 := extend covered170 (entry r1019 r1088 (by norm_num) (by decide) (by decide) (by decide))
theorem covered172 : Covered 172 := extend covered171 (entry r1021 r57204 (by norm_num) (by decide) (by decide) (by decide))
theorem covered173 : Covered 173 := extend covered172 (entry r1031 r5652 (by norm_num) (by decide) (by decide) (by decide))
theorem covered174 : Covered 174 := extend covered173 (entry r1033 r2028 (by norm_num) (by decide) (by decide) (by decide))
theorem covered175 : Covered 175 := extend covered174 (entry r1039 r18044 (by norm_num) (by decide) (by decide) (by decide))
theorem covered176 : Covered 176 := extend covered175 (entry r1049 r2384 (by norm_num) (by decide) (by decide) (by decide))
theorem covered177 : Covered 177 := extend covered176 (entry r1051 r5882 (by norm_num) (by decide) (by decide) (by decide))
theorem covered178 : Covered 178 := extend covered177 (entry r1061 r1362 (by norm_num) (by decide) (by decide) (by decide))
theorem covered179 : Covered 179 := extend covered178 (entry r1063 r2798 (by norm_num) (by decide) (by decide) (by decide))
theorem covered180 : Covered 180 := extend covered179 (entry r1069 r2142 (by norm_num) (by decide) (by decide) (by decide))
theorem covered181 : Covered 181 := extend covered180 (entry r1087 r1908 (by norm_num) (by decide) (by decide) (by decide))
theorem covered182 : Covered 182 := extend covered181 (entry r1091 r18458 (by norm_num) (by decide) (by decide) (by decide))
theorem covered183 : Covered 183 := extend covered182 (entry r1093 r2940 (by norm_num) (by decide) (by decide) (by decide))
theorem covered184 : Covered 184 := extend covered183 (entry r1097 r4958 (by norm_num) (by decide) (by decide) (by decide))
theorem covered185 : Covered 185 := extend covered184 (entry r1103 r9392 (by norm_num) (by decide) (by decide) (by decide))
theorem covered186 : Covered 186 := extend covered185 (entry r1109 r3548 (by norm_num) (by decide) (by decide) (by decide))
theorem covered187 : Covered 187 := extend covered186 (entry r1117 r8364 (by norm_num) (by decide) (by decide) (by decide))
theorem covered188 : Covered 188 := extend covered187 (entry r1123 r2820 (by norm_num) (by decide) (by decide) (by decide))
theorem covered189 : Covered 189 := extend covered188 (entry r1129 r2090 (by norm_num) (by decide) (by decide) (by decide))
theorem covered190 : Covered 190 := extend covered189 (entry r1151 r8082 (by norm_num) (by decide) (by decide) (by decide))
theorem covered191 : Covered 191 := extend covered190 (entry r1153 r7704 (by norm_num) (by decide) (by decide) (by decide))
theorem covered192 : Covered 192 := extend covered191 (entry r1163 r4722 (by norm_num) (by decide) (by decide) (by decide))
theorem covered193 : Covered 193 := extend covered192 (entry r1171 r588 (by norm_num) (by decide) (by decide) (by decide))
theorem covered194 : Covered 194 := extend covered193 (entry r1181 r12044 (by norm_num) (by decide) (by decide) (by decide))
theorem covered195 : Covered 195 := extend covered194 (entry r1187 r16662 (by norm_num) (by decide) (by decide) (by decide))
theorem covered196 : Covered 196 := extend covered195 (entry r1193 r4722 (by norm_num) (by decide) (by decide) (by decide))
theorem covered197 : Covered 197 := extend covered196 (entry r1201 r4094 (by norm_num) (by decide) (by decide) (by decide))
theorem covered198 : Covered 198 := extend covered197 (entry r1213 r32370 (by norm_num) (by decide) (by decide) (by decide))
theorem covered199 : Covered 199 := extend covered198 (entry r1217 r34314 (by norm_num) (by decide) (by decide) (by decide))
theorem covered200 : Covered 200 := extend covered199 (entry r1223 r3002 (by norm_num) (by decide) (by decide) (by decide))
theorem covered201 : Covered 201 := extend covered200 (entry r1229 r1638 (by norm_num) (by decide) (by decide) (by decide))
theorem covered202 : Covered 202 := extend covered201 (entry r1231 r2754 (by norm_num) (by decide) (by decide) (by decide))
theorem covered203 : Covered 203 := extend covered202 (entry r1237 r1020 (by norm_num) (by decide) (by decide) (by decide))
theorem covered204 : Covered 204 := extend covered203 (entry r1249 r20270 (by norm_num) (by decide) (by decide) (by decide))
theorem covered205 : Covered 205 := extend covered204 (entry r1259 r3798 (by norm_num) (by decide) (by decide) (by decide))
theorem covered206 : Covered 206 := extend covered205 (entry r1277 r194 (by norm_num) (by decide) (by decide) (by decide))
theorem covered207 : Covered 207 := extend covered206 (entry r1279 r5190 (by norm_num) (by decide) (by decide) (by decide))
theorem covered208 : Covered 208 := extend covered207 (entry r1283 r9740 (by norm_num) (by decide) (by decide) (by decide))
theorem covered209 : Covered 209 := extend covered208 (entry r1289 r16562 (by norm_num) (by decide) (by decide) (by decide))
theorem covered210 : Covered 210 := extend covered209 (entry r1291 r2268 (by norm_num) (by decide) (by decide) (by decide))
theorem covered211 : Covered 211 := extend covered210 (entry r1297 r12302 (by norm_num) (by decide) (by decide) (by decide))
theorem covered212 : Covered 212 := extend covered211 (entry r1301 r3168 (by norm_num) (by decide) (by decide) (by decide))
theorem covered213 : Covered 213 := extend covered212 (entry r1303 r7794 (by norm_num) (by decide) (by decide) (by decide))
theorem covered214 : Covered 214 := extend covered213 (entry r1307 r8234 (by norm_num) (by decide) (by decide) (by decide))
theorem covered215 : Covered 215 := extend covered214 (entry r1319 r9818 (by norm_num) (by decide) (by decide) (by decide))
theorem covered216 : Covered 216 := extend covered215 (entry r1321 r11252 (by norm_num) (by decide) (by decide) (by decide))
theorem covered217 : Covered 217 := extend covered216 (entry r1327 r16938 (by norm_num) (by decide) (by decide) (by decide))
theorem covered218 : Covered 218 := extend covered217 (entry r1361 r8222 (by norm_num) (by decide) (by decide) (by decide))
theorem covered219 : Covered 219 := extend covered218 (entry r1367 r3720 (by norm_num) (by decide) (by decide) (by decide))
theorem covered220 : Covered 220 := extend covered219 (entry r1373 r33462 (by norm_num) (by decide) (by decide) (by decide))
theorem covered221 : Covered 221 := extend covered220 (entry r1381 r4520 (by norm_num) (by decide) (by decide) (by decide))
theorem covered222 : Covered 222 := extend covered221 (entry r1399 r44270 (by norm_num) (by decide) (by decide) (by decide))
theorem covered223 : Covered 223 := extend covered222 (entry r1409 r200 (by norm_num) (by decide) (by decide) (by decide))
theorem covered224 : Covered 224 := extend covered223 (entry r1423 r4508 (by norm_num) (by decide) (by decide) (by decide))
theorem covered225 : Covered 225 := extend covered224 (entry r1427 r5232 (by norm_num) (by decide) (by decide) (by decide))
theorem covered226 : Covered 226 := extend covered225 (entry r1429 r4814 (by norm_num) (by decide) (by decide) (by decide))
theorem covered227 : Covered 227 := extend covered226 (entry r1433 r3582 (by norm_num) (by decide) (by decide) (by decide))
theorem covered228 : Covered 228 := extend covered227 (entry r1439 r1710 (by norm_num) (by decide) (by decide) (by decide))
theorem covered229 : Covered 229 := extend covered228 (entry r1447 r12434 (by norm_num) (by decide) (by decide) (by decide))
theorem covered230 : Covered 230 := extend covered229 (entry r1451 r12504 (by norm_num) (by decide) (by decide) (by decide))
theorem covered231 : Covered 231 := extend covered230 (entry r1453 r10772 (by norm_num) (by decide) (by decide) (by decide))
theorem covered232 : Covered 232 := extend covered231 (entry r1459 r73310 (by norm_num) (by decide) (by decide) (by decide))
theorem covered233 : Covered 233 := extend covered232 (entry r1471 r5738 (by norm_num) (by decide) (by decide) (by decide))
theorem covered234 : Covered 234 := extend covered233 (entry r1481 r2154 (by norm_num) (by decide) (by decide) (by decide))
theorem covered235 : Covered 235 := extend covered234 (entry r1483 r11904 (by norm_num) (by decide) (by decide) (by decide))
theorem covered236 : Covered 236 := extend covered235 (entry r1487 r24684 (by norm_num) (by decide) (by decide) (by decide))
theorem covered237 : Covered 237 := extend covered236 (entry r1489 r26450 (by norm_num) (by decide) (by decide) (by decide))
theorem covered238 : Covered 238 := extend covered237 (entry r1493 r7412 (by norm_num) (by decide) (by decide) (by decide))
theorem covered239 : Covered 239 := extend covered238 (entry r1499 r12968 (by norm_num) (by decide) (by decide) (by decide))
theorem covered240 : Covered 240 := extend covered239 (entry r1511 r3000 (by norm_num) (by decide) (by decide) (by decide))
theorem covered241 : Covered 241 := extend covered240 (entry r1523 r1812 (by norm_num) (by decide) (by decide) (by decide))
theorem covered242 : Covered 242 := extend covered241 (entry r1531 r6380 (by norm_num) (by decide) (by decide) (by decide))
theorem covered243 : Covered 243 := extend covered242 (entry r1543 r398 (by norm_num) (by decide) (by decide) (by decide))
theorem covered244 : Covered 244 := extend covered243 (entry r1549 r15078 (by norm_num) (by decide) (by decide) (by decide))
theorem covered245 : Covered 245 := extend covered244 (entry r1553 r2130 (by norm_num) (by decide) (by decide) (by decide))
theorem covered246 : Covered 246 := extend covered245 (entry r1559 r25118 (by norm_num) (by decide) (by decide) (by decide))
theorem covered247 : Covered 247 := extend covered246 (entry r1567 r52182 (by norm_num) (by decide) (by decide) (by decide))
theorem covered248 : Covered 248 := extend covered247 (entry r1571 r25154 (by norm_num) (by decide) (by decide) (by decide))
theorem covered249 : Covered 249 := extend covered248 (entry r1579 r9404 (by norm_num) (by decide) (by decide) (by decide))
theorem covered250 : Covered 250 := extend covered249 (entry r1583 r27408 (by norm_num) (by decide) (by decide) (by decide))
theorem covered251 : Covered 251 := extend covered250 (entry r1597 r28182 (by norm_num) (by decide) (by decide) (by decide))
theorem covered252 : Covered 252 := extend covered251 (entry r1601 r20354 (by norm_num) (by decide) (by decide) (by decide))
theorem covered253 : Covered 253 := extend covered252 (entry r1607 r1010 (by norm_num) (by decide) (by decide) (by decide))
theorem covered254 : Covered 254 := extend covered253 (entry r1609 r2054 (by norm_num) (by decide) (by decide) (by decide))
theorem covered255 : Covered 255 := extend covered254 (entry r1613 r10568 (by norm_num) (by decide) (by decide) (by decide))
theorem covered256 : Covered 256 := extend covered255 (entry r1619 r2658 (by norm_num) (by decide) (by decide) (by decide))
theorem covered257 : Covered 257 := extend covered256 (entry r1621 r6552 (by norm_num) (by decide) (by decide) (by decide))
theorem covered258 : Covered 258 := extend covered257 (entry r1627 r1790 (by norm_num) (by decide) (by decide) (by decide))
theorem covered259 : Covered 259 := extend covered258 (entry r1637 r9614 (by norm_num) (by decide) (by decide) (by decide))
theorem covered260 : Covered 260 := extend covered259 (entry r1657 r360 (by norm_num) (by decide) (by decide) (by decide))
theorem covered261 : Covered 261 := extend covered260 (entry r1663 r33740 (by norm_num) (by decide) (by decide) (by decide))
theorem covered262 : Covered 262 := extend covered261 (entry r1667 r12348 (by norm_num) (by decide) (by decide) (by decide))
theorem covered263 : Covered 263 := extend covered262 (entry r1669 r11384 (by norm_num) (by decide) (by decide) (by decide))
theorem covered264 : Covered 264 := extend covered263 (entry r1693 r6522 (by norm_num) (by decide) (by decide) (by decide))
theorem covered265 : Covered 265 := extend covered264 (entry r1697 r17808 (by norm_num) (by decide) (by decide) (by decide))
theorem covered266 : Covered 266 := extend covered265 (entry r1699 r15650 (by norm_num) (by decide) (by decide) (by decide))
theorem covered267 : Covered 267 := extend covered266 (entry r1709 r2664 (by norm_num) (by decide) (by decide) (by decide))
theorem covered268 : Covered 268 := extend covered267 (entry r1721 r19214 (by norm_num) (by decide) (by decide) (by decide))
theorem covered269 : Covered 269 := extend covered268 (entry r1723 r52238 (by norm_num) (by decide) (by decide) (by decide))
theorem covered270 : Covered 270 := extend covered269 (entry r1733 r20358 (by norm_num) (by decide) (by decide) (by decide))
theorem covered271 : Covered 271 := extend covered270 (entry r1741 r5348 (by norm_num) (by decide) (by decide) (by decide))
theorem covered272 : Covered 272 := extend covered271 (entry r1747 r42408 (by norm_num) (by decide) (by decide) (by decide))
theorem covered273 : Covered 273 := extend covered272 (entry r1753 r25658 (by norm_num) (by decide) (by decide) (by decide))
theorem covered274 : Covered 274 := extend covered273 (entry r1759 r1188 (by norm_num) (by decide) (by decide) (by decide))
theorem covered275 : Covered 275 := extend covered274 (entry r1777 r15648 (by norm_num) (by decide) (by decide) (by decide))
theorem covered276 : Covered 276 := extend covered275 (entry r1783 r1118 (by norm_num) (by decide) (by decide) (by decide))
theorem covered277 : Covered 277 := extend covered276 (entry r1787 r6068 (by norm_num) (by decide) (by decide) (by decide))
theorem covered278 : Covered 278 := extend covered277 (entry r1789 r27794 (by norm_num) (by decide) (by decide) (by decide))
theorem covered279 : Covered 279 := extend covered278 (entry r1801 r3660 (by norm_num) (by decide) (by decide) (by decide))
theorem covered280 : Covered 280 := extend covered279 (entry r1811 r822 (by norm_num) (by decide) (by decide) (by decide))
theorem covered281 : Covered 281 := extend covered280 (entry r1823 r4202 (by norm_num) (by decide) (by decide) (by decide))
theorem covered282 : Covered 282 := extend covered281 (entry r1831 r600 (by norm_num) (by decide) (by decide) (by decide))
theorem covered283 : Covered 283 := extend covered282 (entry r1847 r2000 (by norm_num) (by decide) (by decide) (by decide))
theorem covered284 : Covered 284 := extend covered283 (entry r1861 r18128 (by norm_num) (by decide) (by decide) (by decide))
theorem covered285 : Covered 285 := extend covered284 (entry r1867 r14010 (by norm_num) (by decide) (by decide) (by decide))
theorem covered286 : Covered 286 := extend covered285 (entry r1871 r7128 (by norm_num) (by decide) (by decide) (by decide))
theorem covered287 : Covered 287 := extend covered286 (entry r1873 r44520 (by norm_num) (by decide) (by decide) (by decide))
theorem covered288 : Covered 288 := extend covered287 (entry r1877 r13050 (by norm_num) (by decide) (by decide) (by decide))
theorem covered289 : Covered 289 := extend covered288 (entry r1879 r510 (by norm_num) (by decide) (by decide) (by decide))
theorem covered290 : Covered 290 := extend covered289 (entry r1889 r16448 (by norm_num) (by decide) (by decide) (by decide))
theorem covered291 : Covered 291 := extend covered290 (entry r1901 r984 (by norm_num) (by decide) (by decide) (by decide))
theorem covered292 : Covered 292 := extend covered291 (entry r1907 r29210 (by norm_num) (by decide) (by decide) (by decide))
theorem covered293 : Covered 293 := extend covered292 (entry r1913 r51680 (by norm_num) (by decide) (by decide) (by decide))
theorem covered294 : Covered 294 := extend covered293 (entry r1931 r26108 (by norm_num) (by decide) (by decide) (by decide))
theorem covered295 : Covered 295 := extend covered294 (entry r1933 r1232 (by norm_num) (by decide) (by decide) (by decide))
theorem covered296 : Covered 296 := extend covered295 (entry r1949 r10142 (by norm_num) (by decide) (by decide) (by decide))
theorem covered297 : Covered 297 := extend covered296 (entry r1951 r11550 (by norm_num) (by decide) (by decide) (by decide))
theorem covered298 : Covered 298 := extend covered297 (entry r1973 r4952 (by norm_num) (by decide) (by decide) (by decide))
theorem covered299 : Covered 299 := extend covered298 (entry r1979 r7902 (by norm_num) (by decide) (by decide) (by decide))
theorem covered300 : Covered 300 := extend covered299 (entry r1987 r19302 (by norm_num) (by decide) (by decide) (by decide))
theorem covered301 : Covered 301 := extend covered300 (entry r1993 r20682 (by norm_num) (by decide) (by decide) (by decide))
theorem covered302 : Covered 302 := extend covered301 (entry r1997 r19610 (by norm_num) (by decide) (by decide) (by decide))
theorem covered303 : Covered 303 := extend covered302 (entry r1999 r23912 (by norm_num) (by decide) (by decide) (by decide))
theorem covered304 : Covered 304 := extend covered303 (entry r2003 r1658 (by norm_num) (by decide) (by decide) (by decide))
theorem covered305 : Covered 305 := extend covered304 (entry r2011 r8564 (by norm_num) (by decide) (by decide) (by decide))
theorem covered306 : Covered 306 := extend covered305 (entry r2017 r28808 (by norm_num) (by decide) (by decide) (by decide))
theorem covered307 : Covered 307 := extend covered306 (entry r2027 r252 (by norm_num) (by decide) (by decide) (by decide))
theorem covered308 : Covered 308 := extend covered307 (entry r2029 r25448 (by norm_num) (by decide) (by decide) (by decide))
theorem covered309 : Covered 309 := extend covered308 (entry r2039 r26778 (by norm_num) (by decide) (by decide) (by decide))
theorem covered310 : Covered 310 := extend covered309 (entry r2053 r3360 (by norm_num) (by decide) (by decide) (by decide))
theorem covered311 : Covered 311 := extend covered310 (entry r2063 r1500 (by norm_num) (by decide) (by decide) (by decide))
theorem covered312 : Covered 312 := extend covered311 (entry r2069 r21032 (by norm_num) (by decide) (by decide) (by decide))
theorem covered313 : Covered 313 := extend covered312 (entry r2081 r12968 (by norm_num) (by decide) (by decide) (by decide))
theorem covered314 : Covered 314 := extend covered313 (entry r2083 r29684 (by norm_num) (by decide) (by decide) (by decide))
theorem covered315 : Covered 315 := extend covered314 (entry r2087 r22752 (by norm_num) (by decide) (by decide) (by decide))
theorem covered316 : Covered 316 := extend covered315 (entry r2089 r45590 (by norm_num) (by decide) (by decide) (by decide))
theorem covered317 : Covered 317 := extend covered316 (entry r2099 r32084 (by norm_num) (by decide) (by decide) (by decide))
theorem covered318 : Covered 318 := extend covered317 (entry r2111 r6144 (by norm_num) (by decide) (by decide) (by decide))
theorem covered319 : Covered 319 := extend covered318 (entry r2113 r32790 (by norm_num) (by decide) (by decide) (by decide))
theorem covered320 : Covered 320 := extend covered319 (entry r2129 r13670 (by norm_num) (by decide) (by decide) (by decide))
theorem covered321 : Covered 321 := extend covered320 (entry r2131 r660 (by norm_num) (by decide) (by decide) (by decide))
theorem covered322 : Covered 322 := extend covered321 (entry r2137 r36900 (by norm_num) (by decide) (by decide) (by decide))
theorem covered323 : Covered 323 := extend covered322 (entry r2141 r13314 (by norm_num) (by decide) (by decide) (by decide))
theorem covered324 : Covered 324 := extend covered323 (entry r2143 r10800 (by norm_num) (by decide) (by decide) (by decide))
theorem covered325 : Covered 325 := extend covered324 (entry r2153 r1880 (by norm_num) (by decide) (by decide) (by decide))
theorem covered326 : Covered 326 := extend covered325 (entry r2161 r8528 (by norm_num) (by decide) (by decide) (by decide))
theorem covered327 : Covered 327 := extend covered326 (entry r2179 r16140 (by norm_num) (by decide) (by decide) (by decide))
theorem covered328 : Covered 328 := extend covered327 (entry r2203 r30048 (by norm_num) (by decide) (by decide) (by decide))
theorem covered329 : Covered 329 := extend covered328 (entry r2207 r29222 (by norm_num) (by decide) (by decide) (by decide))
theorem covered330 : Covered 330 := extend covered329 (entry r2213 r51204 (by norm_num) (by decide) (by decide) (by decide))
theorem covered331 : Covered 331 := extend covered330 (entry r2221 r5408 (by norm_num) (by decide) (by decide) (by decide))
theorem covered332 : Covered 332 := extend covered331 (entry r2237 r23168 (by norm_num) (by decide) (by decide) (by decide))
theorem covered333 : Covered 333 := extend covered332 (entry r2239 r19404 (by norm_num) (by decide) (by decide) (by decide))
theorem covered334 : Covered 334 := extend covered333 (entry r2243 r5744 (by norm_num) (by decide) (by decide) (by decide))
theorem covered335 : Covered 335 := extend covered334 (entry r2251 r41342 (by norm_num) (by decide) (by decide) (by decide))
theorem covered336 : Covered 336 := extend covered335 (entry r2267 r1890 (by norm_num) (by decide) (by decide) (by decide))
theorem covered337 : Covered 337 := extend covered336 (entry r2269 r17240 (by norm_num) (by decide) (by decide) (by decide))
theorem covered338 : Covered 338 := extend covered337 (entry r2273 r3450 (by norm_num) (by decide) (by decide) (by decide))
theorem covered339 : Covered 339 := extend covered338 (entry r2281 r29148 (by norm_num) (by decide) (by decide) (by decide))
theorem covered340 : Covered 340 := extend covered339 (entry r2287 r17714 (by norm_num) (by decide) (by decide) (by decide))
theorem covered341 : Covered 341 := extend covered340 (entry r2293 r9014 (by norm_num) (by decide) (by decide) (by decide))
theorem covered342 : Covered 342 := extend covered341 (entry r2297 r1754 (by norm_num) (by decide) (by decide) (by decide))
theorem covered343 : Covered 343 := extend covered342 (entry r2309 r3542 (by norm_num) (by decide) (by decide) (by decide))
theorem covered344 : Covered 344 := extend covered343 (entry r2311 r3930 (by norm_num) (by decide) (by decide) (by decide))
theorem covered345 : Covered 345 := extend covered344 (entry r2333 r51972 (by norm_num) (by decide) (by decide) (by decide))
theorem covered346 : Covered 346 := extend covered345 (entry r2339 r45128 (by norm_num) (by decide) (by decide) (by decide))
theorem covered347 : Covered 347 := extend covered346 (entry r2341 r6092 (by norm_num) (by decide) (by decide) (by decide))
theorem covered348 : Covered 348 := extend covered347 (entry r2347 r21962 (by norm_num) (by decide) (by decide) (by decide))
theorem covered349 : Covered 349 := extend covered348 (entry r2351 r79140 (by norm_num) (by decide) (by decide) (by decide))
theorem covered350 : Covered 350 := extend covered349 (entry r2357 r12422 (by norm_num) (by decide) (by decide) (by decide))
theorem covered351 : Covered 351 := extend covered350 (entry r2371 r2180 (by norm_num) (by decide) (by decide) (by decide))
theorem covered352 : Covered 352 := extend covered351 (entry r2377 r42188 (by norm_num) (by decide) (by decide) (by decide))
theorem covered353 : Covered 353 := extend covered352 (entry r2381 r41078 (by norm_num) (by decide) (by decide) (by decide))
theorem covered354 : Covered 354 := extend covered353 (entry r2383 r17940 (by norm_num) (by decide) (by decide) (by decide))
theorem covered355 : Covered 355 := extend covered354 (entry r2389 r43892 (by norm_num) (by decide) (by decide) (by decide))
theorem covered356 : Covered 356 := extend covered355 (entry r2393 r20550 (by norm_num) (by decide) (by decide) (by decide))
theorem covered357 : Covered 357 := extend covered356 (entry r2399 r21800 (by norm_num) (by decide) (by decide) (by decide))
theorem covered358 : Covered 358 := extend covered357 (entry r2411 r33564 (by norm_num) (by decide) (by decide) (by decide))
theorem covered359 : Covered 359 := extend covered358 (entry r2417 r48464 (by norm_num) (by decide) (by decide) (by decide))
theorem covered360 : Covered 360 := extend covered359 (entry r2423 r20750 (by norm_num) (by decide) (by decide) (by decide))
theorem covered361 : Covered 361 := extend covered360 (entry r2437 r37202 (by norm_num) (by decide) (by decide) (by decide))
theorem covered362 : Covered 362 := extend covered361 (entry r2441 r2070 (by norm_num) (by decide) (by decide) (by decide))
theorem covered363 : Covered 363 := extend covered362 (entry r2447 r36900 (by norm_num) (by decide) (by decide) (by decide))
theorem covered364 : Covered 364 := extend covered363 (entry r2459 r17714 (by norm_num) (by decide) (by decide) (by decide))
theorem covered365 : Covered 365 := extend covered364 (entry r2467 r10502 (by norm_num) (by decide) (by decide) (by decide))
theorem covered366 : Covered 366 := extend covered365 (entry r2473 r8148 (by norm_num) (by decide) (by decide) (by decide))
theorem covered367 : Covered 367 := extend covered366 (entry r2477 r32604 (by norm_num) (by decide) (by decide) (by decide))
theorem covered368 : Covered 368 := extend covered367 (entry r2503 r27240 (by norm_num) (by decide) (by decide) (by decide))
theorem covered369 : Covered 369 := extend covered368 (entry r2521 r22112 (by norm_num) (by decide) (by decide) (by decide))
theorem covered370 : Covered 370 := extend covered369 (entry r2531 r1070 (by norm_num) (by decide) (by decide) (by decide))
theorem covered371 : Covered 371 := extend covered370 (entry r2539 r11780 (by norm_num) (by decide) (by decide) (by decide))
theorem covered372 : Covered 372 := extend covered371 (entry r2543 r31152 (by norm_num) (by decide) (by decide) (by decide))
theorem covered373 : Covered 373 := extend covered372 (entry r2549 r8312 (by norm_num) (by decide) (by decide) (by decide))
theorem covered374 : Covered 374 := extend covered373 (entry r2551 r3710 (by norm_num) (by decide) (by decide) (by decide))
theorem covered375 : Covered 375 := extend covered374 (entry r2557 r100748 (by norm_num) (by decide) (by decide) (by decide))
theorem covered376 : Covered 376 := extend covered375 (entry r2579 r33614 (by norm_num) (by decide) (by decide) (by decide))
theorem covered377 : Covered 377 := extend covered376 (entry r2591 r16448 (by norm_num) (by decide) (by decide) (by decide))
theorem covered378 : Covered 378 := extend covered377 (entry r2593 r1130 (by norm_num) (by decide) (by decide) (by decide))
theorem covered379 : Covered 379 := extend covered378 (entry r2609 r18900 (by norm_num) (by decide) (by decide) (by decide))
theorem covered380 : Covered 380 := extend covered379 (entry r2617 r26988 (by norm_num) (by decide) (by decide) (by decide))
theorem covered381 : Covered 381 := extend covered380 (entry r2621 r40824 (by norm_num) (by decide) (by decide) (by decide))
theorem covered382 : Covered 382 := extend covered381 (entry r2633 r21284 (by norm_num) (by decide) (by decide) (by decide))
theorem covered383 : Covered 383 := extend covered382 (entry r2647 r17468 (by norm_num) (by decide) (by decide) (by decide))
theorem covered384 : Covered 384 := extend covered383 (entry r2657 r41162 (by norm_num) (by decide) (by decide) (by decide))
theorem covered385 : Covered 385 := extend covered384 (entry r2659 r2138 (by norm_num) (by decide) (by decide) (by decide))
theorem covered386 : Covered 386 := extend covered385 (entry r2663 r24330 (by norm_num) (by decide) (by decide) (by decide))
theorem covered387 : Covered 387 := extend covered386 (entry r2671 r1482 (by norm_num) (by decide) (by decide) (by decide))
theorem covered388 : Covered 388 := extend covered387 (entry r2677 r1994 (by norm_num) (by decide) (by decide) (by decide))
theorem covered389 : Covered 389 := extend covered388 (entry r2683 r23228 (by norm_num) (by decide) (by decide) (by decide))
theorem covered390 : Covered 390 := extend covered389 (entry r2687 r11412 (by norm_num) (by decide) (by decide) (by decide))
theorem covered391 : Covered 391 := extend covered390 (entry r2689 r2580 (by norm_num) (by decide) (by decide) (by decide))
theorem covered392 : Covered 392 := extend covered391 (entry r2693 r28440 (by norm_num) (by decide) (by decide) (by decide))
theorem covered393 : Covered 393 := extend covered392 (entry r2699 r54288 (by norm_num) (by decide) (by decide) (by decide))
theorem covered394 : Covered 394 := extend covered393 (entry r2707 r31568 (by norm_num) (by decide) (by decide) (by decide))
theorem covered395 : Covered 395 := extend covered394 (entry r2711 r6258 (by norm_num) (by decide) (by decide) (by decide))
theorem covered396 : Covered 396 := extend covered395 (entry r2713 r9834 (by norm_num) (by decide) (by decide) (by decide))
theorem covered397 : Covered 397 := extend covered396 (entry r2719 r1110 (by norm_num) (by decide) (by decide) (by decide))
theorem covered398 : Covered 398 := extend covered397 (entry r2729 r6318 (by norm_num) (by decide) (by decide) (by decide))
theorem covered399 : Covered 399 := extend covered398 (entry r2731 r24470 (by norm_num) (by decide) (by decide) (by decide))
theorem covered400 : Covered 400 := extend covered399 (entry r2741 r32354 (by norm_num) (by decide) (by decide) (by decide))
theorem covered401 : Covered 401 := extend covered400 (entry r2749 r21012 (by norm_num) (by decide) (by decide) (by decide))
theorem covered402 : Covered 402 := extend covered401 (entry r2753 r11924 (by norm_num) (by decide) (by decide) (by decide))
theorem covered403 : Covered 403 := extend covered402 (entry r2767 r24414 (by norm_num) (by decide) (by decide) (by decide))
theorem covered404 : Covered 404 := extend covered403 (entry r2777 r7878 (by norm_num) (by decide) (by decide) (by decide))
theorem covered405 : Covered 405 := extend covered404 (entry r2789 r14732 (by norm_num) (by decide) (by decide) (by decide))
theorem covered406 : Covered 406 := extend covered405 (entry r2791 r16362 (by norm_num) (by decide) (by decide) (by decide))
theorem covered407 : Covered 407 := extend covered406 (entry r2797 r61934 (by norm_num) (by decide) (by decide) (by decide))
theorem covered408 : Covered 408 := extend covered407 (entry r2801 r16452 (by norm_num) (by decide) (by decide) (by decide))
theorem covered409 : Covered 409 := extend covered408 (entry r2803 r77238 (by norm_num) (by decide) (by decide) (by decide))
theorem covered410 : Covered 410 := extend covered409 (entry r2819 r9068 (by norm_num) (by decide) (by decide) (by decide))
theorem covered411 : Covered 411 := extend covered410 (entry r2833 r2544 (by norm_num) (by decide) (by decide) (by decide))
theorem covered412 : Covered 412 := extend covered411 (entry r2837 r31602 (by norm_num) (by decide) (by decide) (by decide))
theorem covered413 : Covered 413 := extend covered412 (entry r2843 r25454 (by norm_num) (by decide) (by decide) (by decide))
theorem covered414 : Covered 414 := extend covered413 (entry r2851 r828 (by norm_num) (by decide) (by decide) (by decide))
theorem covered415 : Covered 415 := extend covered414 (entry r2857 r60344 (by norm_num) (by decide) (by decide) (by decide))
theorem covered416 : Covered 416 := extend covered415 (entry r2861 r33470 (by norm_num) (by decide) (by decide) (by decide))
theorem covered417 : Covered 417 := extend covered416 (entry r2879 r3644 (by norm_num) (by decide) (by decide) (by decide))
theorem covered418 : Covered 418 := extend covered417 (entry r2887 r948 (by norm_num) (by decide) (by decide) (by decide))
theorem covered419 : Covered 419 := extend covered418 (entry r2897 r19088 (by norm_num) (by decide) (by decide) (by decide))
theorem covered420 : Covered 420 := extend covered419 (entry r2903 r20270 (by norm_num) (by decide) (by decide) (by decide))
theorem covered421 : Covered 421 := extend covered420 (entry r2909 r26042 (by norm_num) (by decide) (by decide) (by decide))
theorem covered422 : Covered 422 := extend covered421 (entry r2917 r17490 (by norm_num) (by decide) (by decide) (by decide))
theorem covered423 : Covered 423 := extend covered422 (entry r2927 r28028 (by norm_num) (by decide) (by decide) (by decide))
theorem covered424 : Covered 424 := extend covered423 (entry r2939 r17108 (by norm_num) (by decide) (by decide) (by decide))
theorem covered425 : Covered 425 := extend covered424 (entry r2953 r4020 (by norm_num) (by decide) (by decide) (by decide))
theorem covered426 : Covered 426 := extend covered425 (entry r2957 r35924 (by norm_num) (by decide) (by decide) (by decide))
theorem covered427 : Covered 427 := extend covered426 (entry r2963 r1598 (by norm_num) (by decide) (by decide) (by decide))
theorem covered428 : Covered 428 := extend covered427 (entry r2969 r21564 (by norm_num) (by decide) (by decide) (by decide))
theorem covered429 : Covered 429 := extend covered428 (entry r2971 r11058 (by norm_num) (by decide) (by decide) (by decide))
theorem covered430 : Covered 430 := extend covered429 (entry r2999 r45434 (by norm_num) (by decide) (by decide) (by decide))
theorem covered431 : Covered 431 := extend covered430 (entry r3001 r12504 (by norm_num) (by decide) (by decide) (by decide))
theorem covered432 : Covered 432 := extend covered431 (entry r3011 r9342 (by norm_num) (by decide) (by decide) (by decide))
theorem covered433 : Covered 433 := extend covered432 (entry r3019 r18618 (by norm_num) (by decide) (by decide) (by decide))
theorem covered434 : Covered 434 := extend covered433 (entry r3023 r36008 (by norm_num) (by decide) (by decide) (by decide))
theorem covered435 : Covered 435 := extend covered434 (entry r3037 r23670 (by norm_num) (by decide) (by decide) (by decide))
theorem covered436 : Covered 436 := extend covered435 (entry r3041 r10260 (by norm_num) (by decide) (by decide) (by decide))
theorem covered437 : Covered 437 := extend covered436 (entry r3049 r88212 (by norm_num) (by decide) (by decide) (by decide))
theorem covered438 : Covered 438 := extend covered437 (entry r3061 r16832 (by norm_num) (by decide) (by decide) (by decide))
theorem covered439 : Covered 439 := extend covered438 (entry r3067 r16650 (by norm_num) (by decide) (by decide) (by decide))
theorem covered440 : Covered 440 := extend covered439 (entry r3079 r52904 (by norm_num) (by decide) (by decide) (by decide))
theorem covered441 : Covered 441 := extend covered440 (entry r3083 r21768 (by norm_num) (by decide) (by decide) (by decide))
theorem covered442 : Covered 442 := extend covered441 (entry r3089 r68814 (by norm_num) (by decide) (by decide) (by decide))
theorem covered443 : Covered 443 := extend covered442 (entry r3109 r2768 (by norm_num) (by decide) (by decide) (by decide))
theorem covered444 : Covered 444 := extend covered443 (entry r3119 r45344 (by norm_num) (by decide) (by decide) (by decide))
theorem covered445 : Covered 445 := extend covered444 (entry r3121 r3614 (by norm_num) (by decide) (by decide) (by decide))
theorem covered446 : Covered 446 := extend covered445 (entry r3137 r21180 (by norm_num) (by decide) (by decide) (by decide))
theorem covered447 : Covered 447 := extend covered446 (entry r3163 r35870 (by norm_num) (by decide) (by decide) (by decide))
theorem covered448 : Covered 448 := extend covered447 (entry r3167 r3188 (by norm_num) (by decide) (by decide) (by decide))
theorem covered449 : Covered 449 := extend covered448 (entry r3169 r258 (by norm_num) (by decide) (by decide) (by decide))
theorem covered450 : Covered 450 := extend covered449 (entry r3181 r29474 (by norm_num) (by decide) (by decide) (by decide))
theorem covered451 : Covered 451 := extend covered450 (entry r3187 r4904 (by norm_num) (by decide) (by decide) (by decide))
theorem covered452 : Covered 452 := extend covered451 (entry r3191 r15512 (by norm_num) (by decide) (by decide) (by decide))
theorem covered453 : Covered 453 := extend covered452 (entry r3203 r71318 (by norm_num) (by decide) (by decide) (by decide))
theorem covered454 : Covered 454 := extend covered453 (entry r3209 r23030 (by norm_num) (by decide) (by decide) (by decide))
theorem covered455 : Covered 455 := extend covered454 (entry r3217 r10070 (by norm_num) (by decide) (by decide) (by decide))
theorem covered456 : Covered 456 := extend covered455 (entry r3221 r39192 (by norm_num) (by decide) (by decide) (by decide))
theorem covered457 : Covered 457 := extend covered456 (entry r3229 r52104 (by norm_num) (by decide) (by decide) (by decide))
theorem covered458 : Covered 458 := extend covered457 (entry r3251 r1602 (by norm_num) (by decide) (by decide) (by decide))
theorem covered459 : Covered 459 := extend covered458 (entry r3253 r20394 (by norm_num) (by decide) (by decide) (by decide))
theorem covered460 : Covered 460 := extend covered459 (entry r3257 r129582 (by norm_num) (by decide) (by decide) (by decide))
theorem covered461 : Covered 461 := extend covered460 (entry r3259 r145268 (by norm_num) (by decide) (by decide) (by decide))
theorem covered462 : Covered 462 := extend covered461 (entry r3271 r9420 (by norm_num) (by decide) (by decide) (by decide))
theorem covered463 : Covered 463 := extend covered462 (entry r3299 r14244 (by norm_num) (by decide) (by decide) (by decide))
theorem covered464 : Covered 464 := extend covered463 (entry r3301 r692 (by norm_num) (by decide) (by decide) (by decide))
theorem covered465 : Covered 465 := extend covered464 (entry r3307 r56822 (by norm_num) (by decide) (by decide) (by decide))
theorem covered466 : Covered 466 := extend covered465 (entry r3313 r30854 (by norm_num) (by decide) (by decide) (by decide))
theorem covered467 : Covered 467 := extend covered466 (entry r3319 r86162 (by norm_num) (by decide) (by decide) (by decide))
theorem covered468 : Covered 468 := extend covered467 (entry r3323 r25602 (by norm_num) (by decide) (by decide) (by decide))
theorem covered469 : Covered 469 := extend covered468 (entry r3329 r138518 (by norm_num) (by decide) (by decide) (by decide))
theorem covered470 : Covered 470 := extend covered469 (entry r3331 r31268 (by norm_num) (by decide) (by decide) (by decide))
theorem covered471 : Covered 471 := extend covered470 (entry r3343 r1280 (by norm_num) (by decide) (by decide) (by decide))
theorem covered472 : Covered 472 := extend covered471 (entry r3347 r12672 (by norm_num) (by decide) (by decide) (by decide))
theorem covered473 : Covered 473 := extend covered472 (entry r3359 r18914 (by norm_num) (by decide) (by decide) (by decide))
theorem covered474 : Covered 474 := extend covered473 (entry r3361 r42644 (by norm_num) (by decide) (by decide) (by decide))
theorem covered475 : Covered 475 := extend covered474 (entry r3371 r26634 (by norm_num) (by decide) (by decide) (by decide))
theorem covered476 : Covered 476 := extend covered475 (entry r3373 r39410 (by norm_num) (by decide) (by decide) (by decide))
theorem covered477 : Covered 477 := extend covered476 (entry r3389 r81084 (by norm_num) (by decide) (by decide) (by decide))
theorem covered478 : Covered 478 := extend covered477 (entry r3391 r41912 (by norm_num) (by decide) (by decide) (by decide))
theorem covered479 : Covered 479 := extend covered478 (entry r3407 r49958 (by norm_num) (by decide) (by decide) (by decide))
theorem covered480 : Covered 480 := extend covered479 (entry r3413 r114218 (by norm_num) (by decide) (by decide) (by decide))
theorem covered481 : Covered 481 := extend covered480 (entry r3433 r6984 (by norm_num) (by decide) (by decide) (by decide))
theorem covered482 : Covered 482 := extend covered481 (entry r3449 r4028 (by norm_num) (by decide) (by decide) (by decide))
theorem covered483 : Covered 483 := extend covered482 (entry r3457 r20720 (by norm_num) (by decide) (by decide) (by decide))
theorem covered484 : Covered 484 := extend covered483 (entry r3461 r63720 (by norm_num) (by decide) (by decide) (by decide))
theorem covered485 : Covered 485 := extend covered484 (entry r3463 r43992 (by norm_num) (by decide) (by decide) (by decide))
theorem covered486 : Covered 486 := extend covered485 (entry r3467 r12810 (by norm_num) (by decide) (by decide) (by decide))
theorem covered487 : Covered 487 := extend covered486 (entry r3469 r4350 (by norm_num) (by decide) (by decide) (by decide))
theorem covered488 : Covered 488 := extend covered487 (entry r3491 r37508 (by norm_num) (by decide) (by decide) (by decide))
theorem covered489 : Covered 489 := extend covered488 (entry r3499 r7370 (by norm_num) (by decide) (by decide) (by decide))
theorem covered490 : Covered 490 := extend covered489 (entry r3511 r12698 (by norm_num) (by decide) (by decide) (by decide))
theorem covered491 : Covered 491 := extend covered490 (entry r3517 r23228 (by norm_num) (by decide) (by decide) (by decide))
theorem covered492 : Covered 492 := extend covered491 (entry r3527 r7790 (by norm_num) (by decide) (by decide) (by decide))
theorem covered493 : Covered 493 := extend covered492 (entry r3529 r17240 (by norm_num) (by decide) (by decide) (by decide))
theorem covered494 : Covered 494 := extend covered493 (entry r3533 r122744 (by norm_num) (by decide) (by decide) (by decide))
theorem covered495 : Covered 495 := extend covered494 (entry r3539 r728 (by norm_num) (by decide) (by decide) (by decide))
theorem covered496 : Covered 496 := extend covered495 (entry r3541 r10614 (by norm_num) (by decide) (by decide) (by decide))
theorem covered497 : Covered 497 := extend covered496 (entry r3547 r3362 (by norm_num) (by decide) (by decide) (by decide))
theorem covered498 : Covered 498 := extend covered497 (entry r3557 r12714 (by norm_num) (by decide) (by decide) (by decide))
theorem covered499 : Covered 499 := extend covered498 (entry r3559 r19854 (by norm_num) (by decide) (by decide) (by decide))
theorem covered500 : Covered 500 := extend covered499 (entry r3571 r68210 (by norm_num) (by decide) (by decide) (by decide))

end PrimePrefixCertificate

theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := PrimePrefixCertificate.covered500
