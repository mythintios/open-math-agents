import Std
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Erdos313Port9Statement

def equation {K : Type*} [CommSemiring K] (R c : K) (x : Fin 5 → K) : Prop :=
  c * (∏ i, x i) = R * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j) + 1

def H2 : Prop :=
  ∀ R c p : ℕ, 4 < R → 3 < p → p.Prime → c*p = R+1 →
    (∀ B : ℝ, ∃ x : Fin 5 → ℝ, (∀ i, (p:ℝ) < x i) ∧ B < x 4 ∧
      equation (R:ℝ) (c:ℝ) x) →
    (∀ q : ℕ, q.Prime → ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧
      equation (R:ZMod q) (c:ZMod q) x) →
    ∃ x : Fin 5 → ℕ, Function.Injective x ∧ (∀ i, (x i).Prime) ∧
      (∀ i, p < x i) ∧ equation R c x

end Erdos313Port9Statement


/-!
Refutation of the universal five-prime realization hypothesis at R=9,c=2,p=5.
The real and finite-field premises hold, but no five distinct primes above five
satisfy the integer equation. The arithmetic proof includes the derivation of
every finite search bound and reduces the complete finite check in the kernel.

This refutes the specified auxiliary hypothesis. It does not settle Erdos313.
-/
/-!
Kernel-checkable finite certificate for the terminal port (R,c,p)=(9,2,5).

This file defines the finite search and proves its generic soundness.
Port9Check.lean checks the concrete search by direct kernel reduction.
Port9Bridge.lean proves that every ordered prime solution of the integer port
equation enters this search, derives all bounds, and concludes the full
ordered five-prime exclusion. Its final theorem has no search-bound premises.

No `native_decide`, `sorry`, or new axioms are used. The first three selected
denominators are tested for primality. For the last two, the stronger exclusion
of any two odd denominators is checked, so no large primality calculation is
needed.
-/

namespace Erdos313Port9


def allNat (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (List.range' lo (hi + 1 - lo)).all f

def primeScreen (n : Nat) : Bool :=
  decide (2 ≤ n) && allNat 2 (n - 1) (fun d => n % d != 0)

/-- Elementary divisibility definition of a prime, independent of Mathlib. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d, 2 ≤ d → d < n → n % d ≠ 0

def lower (Q A prev : Nat) : Nat := max (prev + 1) (Q / A + 1)
def upper (terms Q A : Nat) : Nat := (terms * Q + 1) / A

def rejectTwo (Q A prev : Nat) : Bool :=
  allNat (lower Q A prev) (upper 2 Q A) fun p =>
    if p % 2 == 0 then true else
    let den := A * p - Q
    let num := Q * p + 1
    if num % den != 0 then true else
    let q := num / den
    decide (q ≤ p) || (q % 2 == 0)

/-- `fuel` counts prime choices before the final two denominators. -/
def reject : Nat → Nat → Nat → Nat → Bool
  | 0, Q, A, prev => rejectTwo Q A prev
  | fuel + 1, Q, A, prev =>
    allNat (lower Q A prev) (upper (fuel + 3) Q A) fun p =>
      if primeScreen p then reject fuel (Q * p) (A * p - Q) p else true

theorem allNat_sound {lo hi n : Nat} {f : Nat → Bool}
    (h : allNat lo hi f = true) (hlo : lo ≤ n) (hhi : n ≤ hi) :
    f n = true := by
  apply List.all_eq_true.mp h n
  apply List.mem_range'_1.mpr
  constructor
  · exact hlo
  · omega

theorem prime_passes {n : Nat} (h : Prime n) : primeScreen n = true := by
  simp only [primeScreen, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact h.1
  · apply List.all_eq_true.mpr
    intro d hd
    have hd' := List.mem_range'_1.mp hd
    have hdlo : 2 ≤ d := hd'.1
    have hdhi : d < n := by omega
    simpa using h.2 d hdlo hdhi

/-- A precisely bounded search path, not an abbreviation for the unrestricted
port equation. The terminal equation is the exact remaining integer equation.
-/
def HasBoundedPath : Nat → Nat → Nat → Nat → Prop
  | 0, Q, A, prev =>
    ∃ p q, lower Q A prev ≤ p ∧ p ≤ upper 2 Q A ∧
      p % 2 = 1 ∧ p < q ∧ q % 2 = 1 ∧
      0 < A * p - Q ∧ (A * p - Q) * q = Q * p + 1
  | fuel + 1, Q, A, prev =>
    ∃ p, Prime p ∧ lower Q A prev ≤ p ∧ p ≤ upper (fuel + 3) Q A ∧
      HasBoundedPath fuel (Q * p) (A * p - Q) p

theorem rejectTwo_sound {Q A prev : Nat}
    (h : rejectTwo Q A prev = true) : ¬ HasBoundedPath 0 Q A prev := by
  intro hp
  obtain ⟨p, q, hlo, hhi, hpodd, hpq, hqodd, hden, heq⟩ := hp
  have hc := allNat_sound h hlo hhi
  have hquot : (Q * p + 1) / (A * p - Q) = q := by
    rw [← heq]
    exact Nat.mul_div_right q hden
  have hrem : (Q * p + 1) % (A * p - Q) = 0 := by
    rw [← heq]
    exact Nat.mul_mod_right _ _
  simp [hpodd, hrem, hquot, hqodd, Nat.not_le_of_lt hpq] at hc

theorem reject_sound (fuel : Nat) {Q A prev : Nat}
    (h : reject fuel Q A prev = true) : ¬ HasBoundedPath fuel Q A prev := by
  induction fuel generalizing Q A prev with
  | zero => exact rejectTwo_sound h
  | succ fuel ih =>
    intro hp
    obtain ⟨p, hprime, hlo, hhi, hrest⟩ := hp
    have hc := allNat_sound h hlo hhi
    have hs := prime_passes hprime
    simp only [hs, ↓reduceIte] at hc
    exact ih hc hrest


end Erdos313Port9

/-!
Memory-bounded replacement for Port9Check.lean.
Each of the 225 terminal states is checked in a separate kernel invocation.
A generic theorem proves recombination, and the complete first-three-prime
frontier is itself checked by the kernel against the explicit state list.
Do not import this together with Port9Check: it supplies the same final names.
-/

namespace Erdos313Port9

def frontier : Nat → Nat → Nat → Nat → List (Nat × Nat × Nat)
  | 0, Q, A, prev => [(Q, A, prev)]
  | fuel + 1, Q, A, prev =>
    (List.range' (lower Q A prev)
      (upper (fuel + 3) Q A + 1 - lower Q A prev)).flatMap fun p =>
      if primeScreen p then frontier fuel (Q*p) (A*p-Q) p else []

theorem reject_eq_frontier (fuel Q A prev : Nat) :
    reject fuel Q A prev =
      (frontier fuel Q A prev).all (fun s => rejectTwo s.1 s.2.1 s.2.2) := by
  induction fuel generalizing Q A prev with
  | zero => simp [reject, frontier]
  | succ fuel ih =>
    simp only [reject, allNat, frontier, List.all_flatMap]
    apply List.all_congr rfl
    intro p
    cases hps : primeScreen p with
    | false => simp
    | true => simpa [hps] using ih (Q*p) (A*p-Q) p

-- GENERATED_CERTIFICATE_BEGIN

def terminalStates : List (Nat × Nat × Nat) :=
  [
    (343161, 19, 419),
    (344799, 23, 421),
    (352989, 43, 431),
    (354627, 47, 433),
    (359541, 59, 439),
    (362817, 67, 443),
    (367731, 79, 449),
    (374283, 95, 457),
    (377559, 103, 461),
    (379197, 107, 463),
    (382473, 115, 467),
    (392301, 139, 479),
    (398853, 155, 487),
    (402129, 163, 491),
    (408681, 179, 499),
    (411957, 187, 503),
    (416871, 199, 509),
    (426699, 223, 521),
    (428337, 227, 523),
    (443079, 263, 541),
    (447993, 275, 547),
    (456183, 295, 557),
    (461097, 307, 563),
    (466011, 319, 569),
    (467649, 323, 571),
    (472563, 335, 577),
    (480753, 355, 587),
    (485667, 367, 593),
    (490581, 379, 599),
    (492219, 383, 601),
    (497133, 395, 607),
    (502047, 407, 613),
    (505323, 415, 617),
    (506961, 419, 619),
    (516789, 443, 631),
    (524979, 463, 641),
    (526617, 467, 643),
    (529893, 475, 647),
    (534807, 487, 653),
    (539721, 499, 659),
    (541359, 503, 661),
    (551187, 527, 673),
    (554463, 535, 677),
    (559377, 547, 683),
    (565929, 563, 691),
    (574119, 583, 701),
    (580671, 599, 709),
    (588861, 619, 719),
    (595413, 635, 727),
    (600327, 647, 733),
    (605241, 659, 739),
    (608517, 667, 743),
    (615069, 683, 751),
    (619983, 695, 757),
    (623259, 703, 761),
    (629811, 719, 769),
    (633087, 727, 773),
    (644553, 755, 787),
    (652743, 775, 797),
    (662571, 799, 809),
    (664209, 803, 811),
    (672399, 823, 821),
    (674037, 827, 823),
    (677313, 835, 827),
    (678951, 839, 829),
    (687141, 859, 839),
    (698607, 887, 853),
    (701883, 895, 857),
    (703521, 899, 859),
    (706797, 907, 863),
    (718263, 935, 877),
    (721539, 943, 881),
    (723177, 947, 883),
    (726453, 955, 887),
    (742833, 995, 907),
    (746109, 1003, 911),
    (752661, 1019, 919),
    (760851, 1039, 929),
    (767403, 1055, 937),
    (770679, 1063, 941),
    (775593, 1075, 947),
    (780507, 1087, 953),
    (791973, 1115, 967),
    (795249, 1123, 971),
    (800163, 1135, 977),
    (805077, 1147, 983),
    (811629, 1163, 991),
    (816543, 1175, 997),
    (826371, 1199, 1009),
    (829647, 1207, 1013),
    (834561, 1219, 1019),
    (836199, 1223, 1021),
    (844389, 1243, 1031),
    (846027, 1247, 1033),
    (850941, 1259, 1039),
    (859131, 1279, 1049),
    (860769, 1283, 1051),
    (868959, 1303, 1061),
    (870597, 1307, 1063),
    (875511, 1319, 1069),
    (890253, 1355, 1087),
    (893529, 1363, 1091),
    (895167, 1367, 1093),
    (898443, 1375, 1097),
    (903357, 1387, 1103),
    (908271, 1399, 1109),
    (914823, 1415, 1117),
    (919737, 1427, 1123),
    (924651, 1439, 1129),
    (942669, 1483, 1151),
    (944307, 1487, 1153),
    (952497, 1507, 1163),
    (959049, 1523, 1171),
    (967239, 1543, 1181),
    (972153, 1555, 1187),
    (977067, 1567, 1193),
    (983619, 1583, 1201),
    (993447, 1607, 1213),
    (996723, 1615, 1217),
    (1001637, 1627, 1223),
    (1006551, 1639, 1229),
    (56763, 95, 53),
    (63189, 227, 59),
    (65331, 271, 61),
    (71757, 403, 67),
    (76041, 491, 71),
    (78183, 535, 73),
    (84609, 667, 79),
    (88893, 755, 83),
    (95319, 887, 89),
    (103887, 1063, 97),
    (108171, 1151, 101),
    (110313, 1195, 103),
    (114597, 1283, 107),
    (116739, 1327, 109),
    (121023, 1415, 113),
    (136017, 1723, 127),
    (140301, 1811, 131),
    (146727, 1943, 137),
    (148869, 1987, 139),
    (49077, 115, 41),
    (51471, 179, 43),
    (56259, 307, 47),
    (63441, 499, 53),
    (70623, 691, 59),
    (73017, 755, 61),
    (80199, 947, 67),
    (84987, 1075, 71),
    (87381, 1139, 73),
    (94563, 1331, 79),
    (99351, 1459, 83),
    (106533, 1651, 89),
    (116109, 1907, 97),
    (120897, 2035, 101),
    (123291, 2099, 103),
    (128079, 2227, 107),
    (130473, 2291, 109),
    (42021, 59, 29),
    (44919, 163, 31),
    (53613, 475, 37),
    (59409, 683, 41),
    (62307, 787, 43),
    (68103, 995, 47),
    (76797, 1307, 53),
    (85491, 1619, 59),
    (88389, 1723, 61),
    (97083, 2035, 67),
    (102879, 2243, 71),
    (105777, 2347, 73),
    (114471, 2659, 79),
    (120267, 2867, 83),
    (56637, 715, 31),
    (67599, 1207, 37),
    (74907, 1535, 41),
    (78561, 1699, 43),
    (85869, 2027, 47),
    (96831, 2519, 53),
    (107793, 3011, 59),
    (111447, 3175, 61),
    (72261, 1451, 37),
    (80073, 1819, 41),
    (83979, 2003, 43),
    (91791, 2371, 47),
    (103509, 2923, 53),
    (115227, 3475, 59),
    (119133, 3659, 61),
    (95571, 2671, 41),
    (100233, 2915, 43),
    (109557, 3403, 47),
    (123543, 4135, 53),
    (111069, 3523, 43),
    (121401, 4091, 47),
    (136899, 4943, 53),
    (127323, 4435, 47),
    (143577, 5347, 53),
    (24453, 43, 19),
    (29601, 323, 23),
    (37323, 743, 29),
    (39897, 883, 31),
    (47619, 1303, 37),
    (52767, 1583, 41),
    (55341, 1723, 43),
    (60489, 2003, 47),
    (68211, 2423, 53),
    (31977, 635, 19),
    (38709, 1123, 23),
    (48807, 1855, 29),
    (52173, 2099, 31),
    (62271, 2831, 37),
    (69003, 3319, 41),
    (43263, 1523, 23),
    (54549, 2411, 29),
    (58311, 2707, 31),
    (69597, 3595, 37),
    (66033, 3523, 29),
    (70587, 3923, 31),
    (37791, 1279, 19),
    (45747, 1967, 23),
    (57681, 2999, 29),
    (61659, 3343, 31),
    (51129, 2515, 23),
    (64467, 3751, 29),
    (68913, 4163, 31),
    (78039, 5255, 29),
    (66861, 4499, 23)
  ]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem frontier_verified : frontier 3 9 2 5 = terminalStates := by decide +kernel

-- First three primes: (7, 13, 419)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_000 : rejectTwo 343161 19 419 = true := by decide +kernel

-- First three primes: (7, 13, 421)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_001 : rejectTwo 344799 23 421 = true := by decide +kernel

-- First three primes: (7, 13, 431)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_002 : rejectTwo 352989 43 431 = true := by decide +kernel

-- First three primes: (7, 13, 433)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_003 : rejectTwo 354627 47 433 = true := by decide +kernel

-- First three primes: (7, 13, 439)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_004 : rejectTwo 359541 59 439 = true := by decide +kernel

-- First three primes: (7, 13, 443)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_005 : rejectTwo 362817 67 443 = true := by decide +kernel

-- First three primes: (7, 13, 449)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_006 : rejectTwo 367731 79 449 = true := by decide +kernel

-- First three primes: (7, 13, 457)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_007 : rejectTwo 374283 95 457 = true := by decide +kernel

-- First three primes: (7, 13, 461)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_008 : rejectTwo 377559 103 461 = true := by decide +kernel

-- First three primes: (7, 13, 463)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_009 : rejectTwo 379197 107 463 = true := by decide +kernel

-- First three primes: (7, 13, 467)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_010 : rejectTwo 382473 115 467 = true := by decide +kernel

-- First three primes: (7, 13, 479)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_011 : rejectTwo 392301 139 479 = true := by decide +kernel

-- First three primes: (7, 13, 487)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_012 : rejectTwo 398853 155 487 = true := by decide +kernel

-- First three primes: (7, 13, 491)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_013 : rejectTwo 402129 163 491 = true := by decide +kernel

-- First three primes: (7, 13, 499)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_014 : rejectTwo 408681 179 499 = true := by decide +kernel

-- First three primes: (7, 13, 503)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_015 : rejectTwo 411957 187 503 = true := by decide +kernel

-- First three primes: (7, 13, 509)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_016 : rejectTwo 416871 199 509 = true := by decide +kernel

-- First three primes: (7, 13, 521)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_017 : rejectTwo 426699 223 521 = true := by decide +kernel

-- First three primes: (7, 13, 523)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_018 : rejectTwo 428337 227 523 = true := by decide +kernel

-- First three primes: (7, 13, 541)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_019 : rejectTwo 443079 263 541 = true := by decide +kernel

-- First three primes: (7, 13, 547)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_020 : rejectTwo 447993 275 547 = true := by decide +kernel

-- First three primes: (7, 13, 557)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_021 : rejectTwo 456183 295 557 = true := by decide +kernel

-- First three primes: (7, 13, 563)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_022 : rejectTwo 461097 307 563 = true := by decide +kernel

-- First three primes: (7, 13, 569)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_023 : rejectTwo 466011 319 569 = true := by decide +kernel

-- First three primes: (7, 13, 571)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_024 : rejectTwo 467649 323 571 = true := by decide +kernel

-- First three primes: (7, 13, 577)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_025 : rejectTwo 472563 335 577 = true := by decide +kernel

-- First three primes: (7, 13, 587)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_026 : rejectTwo 480753 355 587 = true := by decide +kernel

-- First three primes: (7, 13, 593)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_027 : rejectTwo 485667 367 593 = true := by decide +kernel

-- First three primes: (7, 13, 599)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_028 : rejectTwo 490581 379 599 = true := by decide +kernel

-- First three primes: (7, 13, 601)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_029 : rejectTwo 492219 383 601 = true := by decide +kernel

-- First three primes: (7, 13, 607)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_030 : rejectTwo 497133 395 607 = true := by decide +kernel

-- First three primes: (7, 13, 613)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_031 : rejectTwo 502047 407 613 = true := by decide +kernel

-- First three primes: (7, 13, 617)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_032 : rejectTwo 505323 415 617 = true := by decide +kernel

-- First three primes: (7, 13, 619)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_033 : rejectTwo 506961 419 619 = true := by decide +kernel

-- First three primes: (7, 13, 631)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_034 : rejectTwo 516789 443 631 = true := by decide +kernel

-- First three primes: (7, 13, 641)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_035 : rejectTwo 524979 463 641 = true := by decide +kernel

-- First three primes: (7, 13, 643)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_036 : rejectTwo 526617 467 643 = true := by decide +kernel

-- First three primes: (7, 13, 647)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_037 : rejectTwo 529893 475 647 = true := by decide +kernel

-- First three primes: (7, 13, 653)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_038 : rejectTwo 534807 487 653 = true := by decide +kernel

-- First three primes: (7, 13, 659)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_039 : rejectTwo 539721 499 659 = true := by decide +kernel

-- First three primes: (7, 13, 661)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_040 : rejectTwo 541359 503 661 = true := by decide +kernel

-- First three primes: (7, 13, 673)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_041 : rejectTwo 551187 527 673 = true := by decide +kernel

-- First three primes: (7, 13, 677)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_042 : rejectTwo 554463 535 677 = true := by decide +kernel

-- First three primes: (7, 13, 683)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_043 : rejectTwo 559377 547 683 = true := by decide +kernel

-- First three primes: (7, 13, 691)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_044 : rejectTwo 565929 563 691 = true := by decide +kernel

-- First three primes: (7, 13, 701)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_045 : rejectTwo 574119 583 701 = true := by decide +kernel

-- First three primes: (7, 13, 709)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_046 : rejectTwo 580671 599 709 = true := by decide +kernel

-- First three primes: (7, 13, 719)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_047 : rejectTwo 588861 619 719 = true := by decide +kernel

-- First three primes: (7, 13, 727)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_048 : rejectTwo 595413 635 727 = true := by decide +kernel

-- First three primes: (7, 13, 733)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_049 : rejectTwo 600327 647 733 = true := by decide +kernel

-- First three primes: (7, 13, 739)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_050 : rejectTwo 605241 659 739 = true := by decide +kernel

-- First three primes: (7, 13, 743)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_051 : rejectTwo 608517 667 743 = true := by decide +kernel

-- First three primes: (7, 13, 751)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_052 : rejectTwo 615069 683 751 = true := by decide +kernel

-- First three primes: (7, 13, 757)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_053 : rejectTwo 619983 695 757 = true := by decide +kernel

-- First three primes: (7, 13, 761)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_054 : rejectTwo 623259 703 761 = true := by decide +kernel

-- First three primes: (7, 13, 769)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_055 : rejectTwo 629811 719 769 = true := by decide +kernel

-- First three primes: (7, 13, 773)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_056 : rejectTwo 633087 727 773 = true := by decide +kernel

-- First three primes: (7, 13, 787)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_057 : rejectTwo 644553 755 787 = true := by decide +kernel

-- First three primes: (7, 13, 797)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_058 : rejectTwo 652743 775 797 = true := by decide +kernel

-- First three primes: (7, 13, 809)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_059 : rejectTwo 662571 799 809 = true := by decide +kernel

-- First three primes: (7, 13, 811)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_060 : rejectTwo 664209 803 811 = true := by decide +kernel

-- First three primes: (7, 13, 821)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_061 : rejectTwo 672399 823 821 = true := by decide +kernel

-- First three primes: (7, 13, 823)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_062 : rejectTwo 674037 827 823 = true := by decide +kernel

-- First three primes: (7, 13, 827)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_063 : rejectTwo 677313 835 827 = true := by decide +kernel

-- First three primes: (7, 13, 829)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_064 : rejectTwo 678951 839 829 = true := by decide +kernel

-- First three primes: (7, 13, 839)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_065 : rejectTwo 687141 859 839 = true := by decide +kernel

-- First three primes: (7, 13, 853)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_066 : rejectTwo 698607 887 853 = true := by decide +kernel

-- First three primes: (7, 13, 857)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_067 : rejectTwo 701883 895 857 = true := by decide +kernel

-- First three primes: (7, 13, 859)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_068 : rejectTwo 703521 899 859 = true := by decide +kernel

-- First three primes: (7, 13, 863)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_069 : rejectTwo 706797 907 863 = true := by decide +kernel

-- First three primes: (7, 13, 877)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_070 : rejectTwo 718263 935 877 = true := by decide +kernel

-- First three primes: (7, 13, 881)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_071 : rejectTwo 721539 943 881 = true := by decide +kernel

-- First three primes: (7, 13, 883)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_072 : rejectTwo 723177 947 883 = true := by decide +kernel

-- First three primes: (7, 13, 887)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_073 : rejectTwo 726453 955 887 = true := by decide +kernel

-- First three primes: (7, 13, 907)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_074 : rejectTwo 742833 995 907 = true := by decide +kernel

-- First three primes: (7, 13, 911)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_075 : rejectTwo 746109 1003 911 = true := by decide +kernel

-- First three primes: (7, 13, 919)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_076 : rejectTwo 752661 1019 919 = true := by decide +kernel

-- First three primes: (7, 13, 929)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_077 : rejectTwo 760851 1039 929 = true := by decide +kernel

-- First three primes: (7, 13, 937)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_078 : rejectTwo 767403 1055 937 = true := by decide +kernel

-- First three primes: (7, 13, 941)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_079 : rejectTwo 770679 1063 941 = true := by decide +kernel

-- First three primes: (7, 13, 947)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_080 : rejectTwo 775593 1075 947 = true := by decide +kernel

-- First three primes: (7, 13, 953)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_081 : rejectTwo 780507 1087 953 = true := by decide +kernel

-- First three primes: (7, 13, 967)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_082 : rejectTwo 791973 1115 967 = true := by decide +kernel

-- First three primes: (7, 13, 971)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_083 : rejectTwo 795249 1123 971 = true := by decide +kernel

-- First three primes: (7, 13, 977)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_084 : rejectTwo 800163 1135 977 = true := by decide +kernel

-- First three primes: (7, 13, 983)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_085 : rejectTwo 805077 1147 983 = true := by decide +kernel

-- First three primes: (7, 13, 991)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_086 : rejectTwo 811629 1163 991 = true := by decide +kernel

-- First three primes: (7, 13, 997)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_087 : rejectTwo 816543 1175 997 = true := by decide +kernel

-- First three primes: (7, 13, 1009)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_088 : rejectTwo 826371 1199 1009 = true := by decide +kernel

-- First three primes: (7, 13, 1013)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_089 : rejectTwo 829647 1207 1013 = true := by decide +kernel

-- First three primes: (7, 13, 1019)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_090 : rejectTwo 834561 1219 1019 = true := by decide +kernel

-- First three primes: (7, 13, 1021)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_091 : rejectTwo 836199 1223 1021 = true := by decide +kernel

-- First three primes: (7, 13, 1031)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_092 : rejectTwo 844389 1243 1031 = true := by decide +kernel

-- First three primes: (7, 13, 1033)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_093 : rejectTwo 846027 1247 1033 = true := by decide +kernel

-- First three primes: (7, 13, 1039)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_094 : rejectTwo 850941 1259 1039 = true := by decide +kernel

-- First three primes: (7, 13, 1049)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_095 : rejectTwo 859131 1279 1049 = true := by decide +kernel

-- First three primes: (7, 13, 1051)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_096 : rejectTwo 860769 1283 1051 = true := by decide +kernel

-- First three primes: (7, 13, 1061)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_097 : rejectTwo 868959 1303 1061 = true := by decide +kernel

-- First three primes: (7, 13, 1063)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_098 : rejectTwo 870597 1307 1063 = true := by decide +kernel

-- First three primes: (7, 13, 1069)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_099 : rejectTwo 875511 1319 1069 = true := by decide +kernel

-- First three primes: (7, 13, 1087)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_100 : rejectTwo 890253 1355 1087 = true := by decide +kernel

-- First three primes: (7, 13, 1091)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_101 : rejectTwo 893529 1363 1091 = true := by decide +kernel

-- First three primes: (7, 13, 1093)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_102 : rejectTwo 895167 1367 1093 = true := by decide +kernel

-- First three primes: (7, 13, 1097)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_103 : rejectTwo 898443 1375 1097 = true := by decide +kernel

-- First three primes: (7, 13, 1103)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_104 : rejectTwo 903357 1387 1103 = true := by decide +kernel

-- First three primes: (7, 13, 1109)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_105 : rejectTwo 908271 1399 1109 = true := by decide +kernel

-- First three primes: (7, 13, 1117)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_106 : rejectTwo 914823 1415 1117 = true := by decide +kernel

-- First three primes: (7, 13, 1123)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_107 : rejectTwo 919737 1427 1123 = true := by decide +kernel

-- First three primes: (7, 13, 1129)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_108 : rejectTwo 924651 1439 1129 = true := by decide +kernel

-- First three primes: (7, 13, 1151)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_109 : rejectTwo 942669 1483 1151 = true := by decide +kernel

-- First three primes: (7, 13, 1153)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_110 : rejectTwo 944307 1487 1153 = true := by decide +kernel

-- First three primes: (7, 13, 1163)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_111 : rejectTwo 952497 1507 1163 = true := by decide +kernel

-- First three primes: (7, 13, 1171)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_112 : rejectTwo 959049 1523 1171 = true := by decide +kernel

-- First three primes: (7, 13, 1181)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_113 : rejectTwo 967239 1543 1181 = true := by decide +kernel

-- First three primes: (7, 13, 1187)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_114 : rejectTwo 972153 1555 1187 = true := by decide +kernel

-- First three primes: (7, 13, 1193)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_115 : rejectTwo 977067 1567 1193 = true := by decide +kernel

-- First three primes: (7, 13, 1201)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_116 : rejectTwo 983619 1583 1201 = true := by decide +kernel

-- First three primes: (7, 13, 1213)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_117 : rejectTwo 993447 1607 1213 = true := by decide +kernel

-- First three primes: (7, 13, 1217)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_118 : rejectTwo 996723 1615 1217 = true := by decide +kernel

-- First three primes: (7, 13, 1223)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_119 : rejectTwo 1001637 1627 1223 = true := by decide +kernel

-- First three primes: (7, 13, 1229)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_120 : rejectTwo 1006551 1639 1229 = true := by decide +kernel

-- First three primes: (7, 17, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_121 : rejectTwo 56763 95 53 = true := by decide +kernel

-- First three primes: (7, 17, 59)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_122 : rejectTwo 63189 227 59 = true := by decide +kernel

-- First three primes: (7, 17, 61)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_123 : rejectTwo 65331 271 61 = true := by decide +kernel

-- First three primes: (7, 17, 67)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_124 : rejectTwo 71757 403 67 = true := by decide +kernel

-- First three primes: (7, 17, 71)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_125 : rejectTwo 76041 491 71 = true := by decide +kernel

-- First three primes: (7, 17, 73)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_126 : rejectTwo 78183 535 73 = true := by decide +kernel

-- First three primes: (7, 17, 79)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_127 : rejectTwo 84609 667 79 = true := by decide +kernel

-- First three primes: (7, 17, 83)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_128 : rejectTwo 88893 755 83 = true := by decide +kernel

-- First three primes: (7, 17, 89)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_129 : rejectTwo 95319 887 89 = true := by decide +kernel

-- First three primes: (7, 17, 97)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_130 : rejectTwo 103887 1063 97 = true := by decide +kernel

-- First three primes: (7, 17, 101)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_131 : rejectTwo 108171 1151 101 = true := by decide +kernel

-- First three primes: (7, 17, 103)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_132 : rejectTwo 110313 1195 103 = true := by decide +kernel

-- First three primes: (7, 17, 107)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_133 : rejectTwo 114597 1283 107 = true := by decide +kernel

-- First three primes: (7, 17, 109)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_134 : rejectTwo 116739 1327 109 = true := by decide +kernel

-- First three primes: (7, 17, 113)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_135 : rejectTwo 121023 1415 113 = true := by decide +kernel

-- First three primes: (7, 17, 127)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_136 : rejectTwo 136017 1723 127 = true := by decide +kernel

-- First three primes: (7, 17, 131)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_137 : rejectTwo 140301 1811 131 = true := by decide +kernel

-- First three primes: (7, 17, 137)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_138 : rejectTwo 146727 1943 137 = true := by decide +kernel

-- First three primes: (7, 17, 139)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_139 : rejectTwo 148869 1987 139 = true := by decide +kernel

-- First three primes: (7, 19, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_140 : rejectTwo 49077 115 41 = true := by decide +kernel

-- First three primes: (7, 19, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_141 : rejectTwo 51471 179 43 = true := by decide +kernel

-- First three primes: (7, 19, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_142 : rejectTwo 56259 307 47 = true := by decide +kernel

-- First three primes: (7, 19, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_143 : rejectTwo 63441 499 53 = true := by decide +kernel

-- First three primes: (7, 19, 59)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_144 : rejectTwo 70623 691 59 = true := by decide +kernel

-- First three primes: (7, 19, 61)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_145 : rejectTwo 73017 755 61 = true := by decide +kernel

-- First three primes: (7, 19, 67)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_146 : rejectTwo 80199 947 67 = true := by decide +kernel

-- First three primes: (7, 19, 71)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_147 : rejectTwo 84987 1075 71 = true := by decide +kernel

-- First three primes: (7, 19, 73)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_148 : rejectTwo 87381 1139 73 = true := by decide +kernel

-- First three primes: (7, 19, 79)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_149 : rejectTwo 94563 1331 79 = true := by decide +kernel

-- First three primes: (7, 19, 83)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_150 : rejectTwo 99351 1459 83 = true := by decide +kernel

-- First three primes: (7, 19, 89)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_151 : rejectTwo 106533 1651 89 = true := by decide +kernel

-- First three primes: (7, 19, 97)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_152 : rejectTwo 116109 1907 97 = true := by decide +kernel

-- First three primes: (7, 19, 101)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_153 : rejectTwo 120897 2035 101 = true := by decide +kernel

-- First three primes: (7, 19, 103)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_154 : rejectTwo 123291 2099 103 = true := by decide +kernel

-- First three primes: (7, 19, 107)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_155 : rejectTwo 128079 2227 107 = true := by decide +kernel

-- First three primes: (7, 19, 109)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_156 : rejectTwo 130473 2291 109 = true := by decide +kernel

-- First three primes: (7, 23, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_157 : rejectTwo 42021 59 29 = true := by decide +kernel

-- First three primes: (7, 23, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_158 : rejectTwo 44919 163 31 = true := by decide +kernel

-- First three primes: (7, 23, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_159 : rejectTwo 53613 475 37 = true := by decide +kernel

-- First three primes: (7, 23, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_160 : rejectTwo 59409 683 41 = true := by decide +kernel

-- First three primes: (7, 23, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_161 : rejectTwo 62307 787 43 = true := by decide +kernel

-- First three primes: (7, 23, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_162 : rejectTwo 68103 995 47 = true := by decide +kernel

-- First three primes: (7, 23, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_163 : rejectTwo 76797 1307 53 = true := by decide +kernel

-- First three primes: (7, 23, 59)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_164 : rejectTwo 85491 1619 59 = true := by decide +kernel

-- First three primes: (7, 23, 61)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_165 : rejectTwo 88389 1723 61 = true := by decide +kernel

-- First three primes: (7, 23, 67)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_166 : rejectTwo 97083 2035 67 = true := by decide +kernel

-- First three primes: (7, 23, 71)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_167 : rejectTwo 102879 2243 71 = true := by decide +kernel

-- First three primes: (7, 23, 73)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_168 : rejectTwo 105777 2347 73 = true := by decide +kernel

-- First three primes: (7, 23, 79)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_169 : rejectTwo 114471 2659 79 = true := by decide +kernel

-- First three primes: (7, 23, 83)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_170 : rejectTwo 120267 2867 83 = true := by decide +kernel

-- First three primes: (7, 29, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_171 : rejectTwo 56637 715 31 = true := by decide +kernel

-- First three primes: (7, 29, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_172 : rejectTwo 67599 1207 37 = true := by decide +kernel

-- First three primes: (7, 29, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_173 : rejectTwo 74907 1535 41 = true := by decide +kernel

-- First three primes: (7, 29, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_174 : rejectTwo 78561 1699 43 = true := by decide +kernel

-- First three primes: (7, 29, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_175 : rejectTwo 85869 2027 47 = true := by decide +kernel

-- First three primes: (7, 29, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_176 : rejectTwo 96831 2519 53 = true := by decide +kernel

-- First three primes: (7, 29, 59)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_177 : rejectTwo 107793 3011 59 = true := by decide +kernel

-- First three primes: (7, 29, 61)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_178 : rejectTwo 111447 3175 61 = true := by decide +kernel

-- First three primes: (7, 31, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_179 : rejectTwo 72261 1451 37 = true := by decide +kernel

-- First three primes: (7, 31, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_180 : rejectTwo 80073 1819 41 = true := by decide +kernel

-- First three primes: (7, 31, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_181 : rejectTwo 83979 2003 43 = true := by decide +kernel

-- First three primes: (7, 31, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_182 : rejectTwo 91791 2371 47 = true := by decide +kernel

-- First three primes: (7, 31, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_183 : rejectTwo 103509 2923 53 = true := by decide +kernel

-- First three primes: (7, 31, 59)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_184 : rejectTwo 115227 3475 59 = true := by decide +kernel

-- First three primes: (7, 31, 61)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_185 : rejectTwo 119133 3659 61 = true := by decide +kernel

-- First three primes: (7, 37, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_186 : rejectTwo 95571 2671 41 = true := by decide +kernel

-- First three primes: (7, 37, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_187 : rejectTwo 100233 2915 43 = true := by decide +kernel

-- First three primes: (7, 37, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_188 : rejectTwo 109557 3403 47 = true := by decide +kernel

-- First three primes: (7, 37, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_189 : rejectTwo 123543 4135 53 = true := by decide +kernel

-- First three primes: (7, 41, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_190 : rejectTwo 111069 3523 43 = true := by decide +kernel

-- First three primes: (7, 41, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_191 : rejectTwo 121401 4091 47 = true := by decide +kernel

-- First three primes: (7, 41, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_192 : rejectTwo 136899 4943 53 = true := by decide +kernel

-- First three primes: (7, 43, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_193 : rejectTwo 127323 4435 47 = true := by decide +kernel

-- First three primes: (7, 43, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_194 : rejectTwo 143577 5347 53 = true := by decide +kernel

-- First three primes: (11, 13, 19)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_195 : rejectTwo 24453 43 19 = true := by decide +kernel

-- First three primes: (11, 13, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_196 : rejectTwo 29601 323 23 = true := by decide +kernel

-- First three primes: (11, 13, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_197 : rejectTwo 37323 743 29 = true := by decide +kernel

-- First three primes: (11, 13, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_198 : rejectTwo 39897 883 31 = true := by decide +kernel

-- First three primes: (11, 13, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_199 : rejectTwo 47619 1303 37 = true := by decide +kernel

-- First three primes: (11, 13, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_200 : rejectTwo 52767 1583 41 = true := by decide +kernel

-- First three primes: (11, 13, 43)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_201 : rejectTwo 55341 1723 43 = true := by decide +kernel

-- First three primes: (11, 13, 47)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_202 : rejectTwo 60489 2003 47 = true := by decide +kernel

-- First three primes: (11, 13, 53)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_203 : rejectTwo 68211 2423 53 = true := by decide +kernel

-- First three primes: (11, 17, 19)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_204 : rejectTwo 31977 635 19 = true := by decide +kernel

-- First three primes: (11, 17, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_205 : rejectTwo 38709 1123 23 = true := by decide +kernel

-- First three primes: (11, 17, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_206 : rejectTwo 48807 1855 29 = true := by decide +kernel

-- First three primes: (11, 17, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_207 : rejectTwo 52173 2099 31 = true := by decide +kernel

-- First three primes: (11, 17, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_208 : rejectTwo 62271 2831 37 = true := by decide +kernel

-- First three primes: (11, 17, 41)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_209 : rejectTwo 69003 3319 41 = true := by decide +kernel

-- First three primes: (11, 19, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_210 : rejectTwo 43263 1523 23 = true := by decide +kernel

-- First three primes: (11, 19, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_211 : rejectTwo 54549 2411 29 = true := by decide +kernel

-- First three primes: (11, 19, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_212 : rejectTwo 58311 2707 31 = true := by decide +kernel

-- First three primes: (11, 19, 37)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_213 : rejectTwo 69597 3595 37 = true := by decide +kernel

-- First three primes: (11, 23, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_214 : rejectTwo 66033 3523 29 = true := by decide +kernel

-- First three primes: (11, 23, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_215 : rejectTwo 70587 3923 31 = true := by decide +kernel

-- First three primes: (13, 17, 19)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_216 : rejectTwo 37791 1279 19 = true := by decide +kernel

-- First three primes: (13, 17, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_217 : rejectTwo 45747 1967 23 = true := by decide +kernel

-- First three primes: (13, 17, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_218 : rejectTwo 57681 2999 29 = true := by decide +kernel

-- First three primes: (13, 17, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_219 : rejectTwo 61659 3343 31 = true := by decide +kernel

-- First three primes: (13, 19, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_220 : rejectTwo 51129 2515 23 = true := by decide +kernel

-- First three primes: (13, 19, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_221 : rejectTwo 64467 3751 29 = true := by decide +kernel

-- First three primes: (13, 19, 31)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_222 : rejectTwo 68913 4163 31 = true := by decide +kernel

-- First three primes: (13, 23, 29)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_223 : rejectTwo 78039 5255 29 = true := by decide +kernel

-- First three primes: (17, 19, 23)
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem terminalCheck_224 : rejectTwo 66861 4499 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem all_terminals_verified :
    terminalStates.all (fun s => rejectTwo s.1 s.2.1 s.2.2) = true := by
  simp only [terminalStates, List.all_cons, List.all_nil,
    terminalCheck_000,
    terminalCheck_001,
    terminalCheck_002,
    terminalCheck_003,
    terminalCheck_004,
    terminalCheck_005,
    terminalCheck_006,
    terminalCheck_007,
    terminalCheck_008,
    terminalCheck_009,
    terminalCheck_010,
    terminalCheck_011,
    terminalCheck_012,
    terminalCheck_013,
    terminalCheck_014,
    terminalCheck_015,
    terminalCheck_016,
    terminalCheck_017,
    terminalCheck_018,
    terminalCheck_019,
    terminalCheck_020,
    terminalCheck_021,
    terminalCheck_022,
    terminalCheck_023,
    terminalCheck_024,
    terminalCheck_025,
    terminalCheck_026,
    terminalCheck_027,
    terminalCheck_028,
    terminalCheck_029,
    terminalCheck_030,
    terminalCheck_031,
    terminalCheck_032,
    terminalCheck_033,
    terminalCheck_034,
    terminalCheck_035,
    terminalCheck_036,
    terminalCheck_037,
    terminalCheck_038,
    terminalCheck_039,
    terminalCheck_040,
    terminalCheck_041,
    terminalCheck_042,
    terminalCheck_043,
    terminalCheck_044,
    terminalCheck_045,
    terminalCheck_046,
    terminalCheck_047,
    terminalCheck_048,
    terminalCheck_049,
    terminalCheck_050,
    terminalCheck_051,
    terminalCheck_052,
    terminalCheck_053,
    terminalCheck_054,
    terminalCheck_055,
    terminalCheck_056,
    terminalCheck_057,
    terminalCheck_058,
    terminalCheck_059,
    terminalCheck_060,
    terminalCheck_061,
    terminalCheck_062,
    terminalCheck_063,
    terminalCheck_064,
    terminalCheck_065,
    terminalCheck_066,
    terminalCheck_067,
    terminalCheck_068,
    terminalCheck_069,
    terminalCheck_070,
    terminalCheck_071,
    terminalCheck_072,
    terminalCheck_073,
    terminalCheck_074,
    terminalCheck_075,
    terminalCheck_076,
    terminalCheck_077,
    terminalCheck_078,
    terminalCheck_079,
    terminalCheck_080,
    terminalCheck_081,
    terminalCheck_082,
    terminalCheck_083,
    terminalCheck_084,
    terminalCheck_085,
    terminalCheck_086,
    terminalCheck_087,
    terminalCheck_088,
    terminalCheck_089,
    terminalCheck_090,
    terminalCheck_091,
    terminalCheck_092,
    terminalCheck_093,
    terminalCheck_094,
    terminalCheck_095,
    terminalCheck_096,
    terminalCheck_097,
    terminalCheck_098,
    terminalCheck_099,
    terminalCheck_100,
    terminalCheck_101,
    terminalCheck_102,
    terminalCheck_103,
    terminalCheck_104,
    terminalCheck_105,
    terminalCheck_106,
    terminalCheck_107,
    terminalCheck_108,
    terminalCheck_109,
    terminalCheck_110,
    terminalCheck_111,
    terminalCheck_112,
    terminalCheck_113,
    terminalCheck_114,
    terminalCheck_115,
    terminalCheck_116,
    terminalCheck_117,
    terminalCheck_118,
    terminalCheck_119,
    terminalCheck_120,
    terminalCheck_121,
    terminalCheck_122,
    terminalCheck_123,
    terminalCheck_124,
    terminalCheck_125,
    terminalCheck_126,
    terminalCheck_127,
    terminalCheck_128,
    terminalCheck_129,
    terminalCheck_130,
    terminalCheck_131,
    terminalCheck_132,
    terminalCheck_133,
    terminalCheck_134,
    terminalCheck_135,
    terminalCheck_136,
    terminalCheck_137,
    terminalCheck_138,
    terminalCheck_139,
    terminalCheck_140,
    terminalCheck_141,
    terminalCheck_142,
    terminalCheck_143,
    terminalCheck_144,
    terminalCheck_145,
    terminalCheck_146,
    terminalCheck_147,
    terminalCheck_148,
    terminalCheck_149,
    terminalCheck_150,
    terminalCheck_151,
    terminalCheck_152,
    terminalCheck_153,
    terminalCheck_154,
    terminalCheck_155,
    terminalCheck_156,
    terminalCheck_157,
    terminalCheck_158,
    terminalCheck_159,
    terminalCheck_160,
    terminalCheck_161,
    terminalCheck_162,
    terminalCheck_163,
    terminalCheck_164,
    terminalCheck_165,
    terminalCheck_166,
    terminalCheck_167,
    terminalCheck_168,
    terminalCheck_169,
    terminalCheck_170,
    terminalCheck_171,
    terminalCheck_172,
    terminalCheck_173,
    terminalCheck_174,
    terminalCheck_175,
    terminalCheck_176,
    terminalCheck_177,
    terminalCheck_178,
    terminalCheck_179,
    terminalCheck_180,
    terminalCheck_181,
    terminalCheck_182,
    terminalCheck_183,
    terminalCheck_184,
    terminalCheck_185,
    terminalCheck_186,
    terminalCheck_187,
    terminalCheck_188,
    terminalCheck_189,
    terminalCheck_190,
    terminalCheck_191,
    terminalCheck_192,
    terminalCheck_193,
    terminalCheck_194,
    terminalCheck_195,
    terminalCheck_196,
    terminalCheck_197,
    terminalCheck_198,
    terminalCheck_199,
    terminalCheck_200,
    terminalCheck_201,
    terminalCheck_202,
    terminalCheck_203,
    terminalCheck_204,
    terminalCheck_205,
    terminalCheck_206,
    terminalCheck_207,
    terminalCheck_208,
    terminalCheck_209,
    terminalCheck_210,
    terminalCheck_211,
    terminalCheck_212,
    terminalCheck_213,
    terminalCheck_214,
    terminalCheck_215,
    terminalCheck_216,
    terminalCheck_217,
    terminalCheck_218,
    terminalCheck_219,
    terminalCheck_220,
    terminalCheck_221,
    terminalCheck_222,
    terminalCheck_223,
    terminalCheck_224, Bool.true_and]

theorem port9_computation : reject 3 9 2 5 = true := by
  rw [reject_eq_frontier, frontier_verified]
  exact all_terminals_verified

theorem no_bounded_path : ¬ HasBoundedPath 3 9 2 5 :=
  reject_sound 3 port9_computation


end Erdos313Port9

/-!
Complete arithmetic bridge for the port (9,2,5), using Std only.

The final theorem excludes ordered primes 5<a<b<c<d<e satisfying
  2abcde = 9(bcde+acde+abde+abce+abcd)+1.

`Prime n` means 2≤n and every proper divisor candidate 2≤d<n has
n%d≠0. This is the ordinary elementary prime predicate, stated explicitly
because Mathlib's Nat.Prime is unavailable in this environment.

The proof includes the derived search bounds and the exact state update.
It does not claim to be the registered Fin 5 H2 theorem: sorting an arbitrary
injective five-tuple and translating Mathlib's Nat.Prime remain integration
steps. No unproved mathematics remains in the displayed ordered theorem.
-/

namespace Erdos313Port9

theorem prime_iff_divisor_property (n : Nat) :
    Prime n ↔ 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  constructor
  · intro hn
    refine ⟨hn.1, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    by_cases he : d = n
    · exact Or.inr he
    have hnpos : 0 < n := by have := hn.1; omega
    have hdle := Nat.le_of_dvd hnpos hd
    have hd0 : d ≠ 0 := by
      intro hz
      subst d
      have := Nat.eq_zero_of_zero_dvd hd
      omega
    have hd2 : 2 ≤ d := by omega
    have hdlt : d < n := by omega
    exact False.elim ((hn.2 d hd2 hdlt) (Nat.mod_eq_zero_of_dvd hd))
  · intro hn
    refine ⟨hn.1, ?_⟩
    intro d hd2 hdlt hz
    have hdiv := hn.2 d (Nat.dvd_of_mod_eq_zero hz)
    omega

def product : List Nat → Nat
  | [] => 1
  | p :: ps => p * product ps

def cofactors : List Nat → Nat
  | [] => 0
  | p :: ps => product ps + p * cofactors ps

def IncreasingFrom (prev : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => prev < p ∧ IncreasingFrom p ps

theorem product_pos (ps : List Nat) (h : ∀ p ∈ ps, 0 < p) : 0 < product ps := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    exact Nat.mul_pos (h p (by simp)) (ih (by intro q hq; exact h q (by simp [hq])))

theorem increasing_lower {prev : Nat} {ps : List Nat} (h : IncreasingFrom prev ps) :
    ∀ q ∈ ps, prev < q := by
  induction ps generalizing prev with
  | nil => simp
  | cons p ps ih =>
    intro q hq
    rcases List.mem_cons.mp hq with hqp | hqp
    · subst q; exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 q hqp)

theorem cofactor_bound (p : Nat) (ps : List Nat)
    (h : ∀ q ∈ ps, p ≤ q) : p * cofactors ps ≤ ps.length * product ps := by
  induction ps with
  | nil => simp [cofactors, product]
  | cons q qs ih =>
    have hq : p ≤ q := h q (by simp)
    have ht : ∀ r ∈ qs, p ≤ r := by intro r hr; exact h r (by simp [hr])
    have h1 := Nat.mul_le_mul_right (product qs) hq
    have h2 := Nat.mul_le_mul_left q (ih ht)
    simp only [cofactors, product, List.length_cons]
    grind

/-- Positivity and the exact state update follow from the integer port equation. -/
theorem state_update {Q A p : Nat} {ps : List Nat}
    (hsol : A * product (p :: ps) = Q * cofactors (p :: ps) + 1) :
    Q < A * p ∧ (A * p - Q) * product ps = (Q * p) * cofactors ps + 1 := by
  have hlarge : Q < A * p := by
    apply Nat.lt_of_not_ge
    intro hle
    have hm := Nat.mul_le_mul_right (product ps) hle
    simp only [product, cofactors] at hsol
    grind
  constructor
  · exact hlarge
  · have hadd := Nat.sub_add_cancel (Nat.le_of_lt hlarge)
    simp only [product, cofactors] at hsol
    grind

theorem head_bounds {Q A p : Nat} {ps : List Nat}
    (hA : 0 < A) (hpp : 0 < p)
    (hpos : ∀ q ∈ ps, 0 < q)
    (hmin : ∀ q ∈ ps, p ≤ q)
    (hsol : A * product (p :: ps) = Q * cofactors (p :: ps) + 1) :
    Q / A < p ∧ p ≤ upper (ps.length + 1) Q A := by
  have hu := state_update hsol
  constructor
  · apply (Nat.div_lt_iff_lt_mul hA).mpr
    simpa [Nat.mul_comm] using hu.1
  · have hpB : p ≤ product (p :: ps) :=
      Nat.le_mul_of_pos_right p (product_pos ps hpos)
    have hB : 0 < product (p :: ps) :=
      Nat.mul_pos hpp (product_pos ps hpos)
    have hc := cofactor_bound p (p :: ps) (by
      intro q hq
      rcases List.mem_cons.mp hq with heq | hm
      · subst q; exact Nat.le_refl _
      · exact hmin q hm)
    have hcQ := Nat.mul_le_mul_left Q hc
    have hscaled := congrArg (fun z : Nat => p * z) hsol
    have hle : (p * A) * product (p :: ps) ≤
        ((ps.length + 1) * Q + 1) * product (p :: ps) := by
      simp only [List.length_cons] at hcQ
      grind
    have hcancel := Nat.le_of_mul_le_mul_right hle hB
    exact (Nat.le_div_iff_mul_le hA).mpr hcancel

theorem prime_odd {p : Nat} (hp : Prime p) (hlarge : 2 < p) : p % 2 = 1 := by
  have hn := hp.2 2 (by decide) hlarge
  have hm := Nat.mod_lt p (by decide : 0 < 2)
  omega

/-- Every ordered solution of the original integer residual equation enters
the finite search. In particular, the search bounds are proved here rather
than supplied as assumptions of the final arithmetic theorem.
-/
theorem equation_to_path (fuel : Nat) (ps : List Nat) {Q A prev : Nat}
    (hlen : ps.length = fuel + 2) (hA : 0 < A) (hprev : 2 ≤ prev)
    (hprime : ∀ p ∈ ps, Prime p) (hinc : IncreasingFrom prev ps)
    (hsol : A * product ps = Q * cofactors ps + 1) :
    HasBoundedPath fuel Q A prev := by
  induction fuel generalizing Q A prev ps with
  | zero =>
    cases ps with
    | nil => simp at hlen
    | cons p tail =>
      cases tail with
      | nil => simp at hlen
      | cons q rest =>
        have hz : rest.length = 0 := by simp only [List.length_cons] at hlen; omega
        have he : rest = [] := by simpa using hz
        subst rest
        have hp : Prime p := hprime p (by simp)
        have hq : Prime q := hprime q (by simp)
        have hpos : ∀ r ∈ [q], 0 < r := by
          intro r hr
          have he : r = q := by simpa using hr
          subst r
          have := hq.1
          omega
        have hmin : ∀ r ∈ [q], p ≤ r := by
          intro r hr
          have he : r = q := by simpa using hr
          subst r
          exact Nat.le_of_lt hinc.2.1
        have hpp : 0 < p := by have := hp.1; omega
        have hb := head_bounds hA hpp hpos hmin hsol
        have hu := state_update hsol
        refine ⟨p, q, ?_, ?_, ?_, hinc.2.1, ?_, ?_, ?_⟩
        · unfold lower
          have := hinc.1
          omega
        · simpa using hb.2
        · apply prime_odd hp
          have := hinc.1
          omega
        · apply prime_odd hq
          have := hinc.1
          have := hinc.2.1
          omega
        · omega
        · simpa [product, cofactors] using hu.2
  | succ fuel ih =>
    cases ps with
    | nil => simp at hlen
    | cons p qs =>
      have hlen' : qs.length = fuel + 2 := by simp at hlen; omega
      have hp : Prime p := hprime p (by simp)
      have ht : ∀ q ∈ qs, Prime q := by
        intro q hq
        exact hprime q (by simp [hq])
      have hpos : ∀ q ∈ qs, 0 < q := by
        intro q hq
        have := (ht q hq).1
        omega
      have hmin : ∀ q ∈ qs, p ≤ q := by
        intro q hq
        exact Nat.le_of_lt (increasing_lower hinc.2 q hq)
      have hpp : 0 < p := by have := hp.1; omega
      have hb := head_bounds hA hpp hpos hmin hsol
      have hu := state_update hsol
      refine ⟨p, hp, ?_, ?_, ?_⟩
      · unfold lower
        have := hinc.1
        omega
      · simpa [hlen', Nat.add_assoc] using hb.2
      · exact ih qs hlen' (by omega) hp.1 ht hinc.2 hu.2

/-- Full ordered five-prime exclusion for the integer port equation.
No search-bound assumptions occur in this theorem.
-/
theorem no_five_prime_port
    (a b c d e : Nat)
    (ha : Prime a) (hb : Prime b) (hc : Prime c) (hd : Prime d) (he : Prime e)
    (h5 : 5 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ¬ (2 * product [a,b,c,d,e] = 9 * cofactors [a,b,c,d,e] + 1) := by
  intro hsol
  have hpr : ∀ p ∈ [a,b,c,d,e], Prime p := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
  have hi : IncreasingFrom 5 [a,b,c,d,e] :=
    ⟨h5, hab, hbc, hcd, hde, True.intro⟩
  exact no_bounded_path
    (equation_to_path 3 [a,b,c,d,e] (by rfl) (by decide) (by decide) hpr hi hsol)

/-- The same theorem with the cofactor polynomial written out explicitly. -/
theorem no_five_prime_port_expanded
    (a b c d e : Nat)
    (ha : Prime a) (hb : Prime b) (hc : Prime c) (hd : Prime d) (he : Prime e)
    (h5 : 5 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    ¬ (2 * (a*b*c*d*e) =
      9 * (b*c*d*e + a*c*d*e + a*b*d*e + a*b*c*e + a*b*c*d) + 1) := by
  intro h
  apply no_five_prime_port a b c d e ha hb hc hd he h5 hab hbc hcd hde
  simp only [product, cofactors]
  grind


end Erdos313Port9

/-!
Arithmetic adapter for the exact five-coordinate terminal-port statement.
This file preserves the independently checked Std proof and transports its
ordered theorem to an arbitrary injective `Fin 5` tuple of Mathlib primes.
-/

open Finset

namespace Erdos313Port9Adapter

theorem prime_to_checked {n : ℕ} (hn : n.Prime) : Erdos313Port9.Prime n :=
  (Erdos313Port9.prime_iff_divisor_property n).mpr (Nat.prime_def.mp hn)

private def setProduct (S : Finset ℕ) : ℕ := ∏ x ∈ S, x

private def setCofactors (S : Finset ℕ) : ℕ :=
  ∑ x ∈ S, setProduct (S.erase x)

private theorem product_image {ι : Type*} (S : Finset ι) (x : ι → ℕ)
    (hx : Function.Injective x) :
    setProduct (S.image x) = ∏ i ∈ S, x i := by
  unfold setProduct
  exact Finset.prod_image (fun i _ j _ he => hx he)

private theorem cofactors_image {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℕ) (hx : Function.Injective x) :
    setCofactors (S.image x) = ∑ i ∈ S, ∏ j ∈ S.erase i, x j := by
  unfold setCofactors
  rw [Finset.sum_image (fun i _ j _ he => hx he)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.image_erase hx S i]
  exact product_image _ _ hx

private theorem expand_equation (x : Fin 5 → ℕ)
    (heq : 2 * (∏ i, x i) =
      9 * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j) + 1) :
    2 * (x 0*x 1*x 2*x 3*x 4) =
      9 * (x 1*x 2*x 3*x 4 + x 0*x 2*x 3*x 4 +
        x 0*x 1*x 3*x 4 + x 0*x 1*x 2*x 4 + x 0*x 1*x 2*x 3) + 1 := by
  have hu : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  simp [hu, Finset.erase_insert_of_ne] at heq
  nlinarith [heq]

/-- No injective five-tuple of primes greater than five fills the port (9,2). -/
theorem no_fin5_port (x : Fin 5 → ℕ)
    (hx : Function.Injective x) (hprime : ∀ i, (x i).Prime)
    (habove : ∀ i, 5 < x i) :
    ¬ (2 * (∏ i, x i) =
      9 * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j) + 1) := by
  classical
  intro heq
  let S : Finset ℕ := Finset.univ.image x
  have hcard : S.card = 5 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hx]
    simp
  let y : Fin 5 ↪o ℕ := S.orderEmbOfFin hcard
  have hymem (i : Fin 5) : y i ∈ S := S.orderEmbOfFin_mem hcard i
  have hyimage : Finset.univ.image y = S := S.image_orderEmbOfFin_univ hcard
  have hyprime (i : Fin 5) : Erdos313Port9.Prime (y i) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hymem i)
    rw [← hj]
    exact prime_to_checked (hprime j)
  have hyabove (i : Fin 5) : 5 < y i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hymem i)
    rw [← hj]
    exact habove j
  have hpx : setProduct S = ∏ i, x i := by
    exact product_image Finset.univ x hx
  have hdx : setCofactors S = ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j := by
    exact cofactors_image Finset.univ x hx
  have hpy : setProduct S = ∏ i, y i := by
    rw [← hyimage]
    exact product_image Finset.univ y y.injective
  have hdy : setCofactors S = ∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, y j := by
    rw [← hyimage]
    exact cofactors_image Finset.univ y y.injective
  have hyeq : 2 * (∏ i, y i) =
      9 * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, y j) + 1 := by
    rw [← hpy, ← hdy, hpx, hdx]
    exact heq
  apply Erdos313Port9.no_five_prime_port_expanded
    (y 0) (y 1) (y 2) (y 3) (y 4)
    (hyprime 0) (hyprime 1) (hyprime 2) (hyprime 3) (hyprime 4)
    (hyabove 0)
    (y.strictMono (by decide : (0 : Fin 5) < 1))
    (y.strictMono (by decide : (1 : Fin 5) < 2))
    (y.strictMono (by decide : (2 : Fin 5) < 3))
    (y.strictMono (by decide : (3 : Fin 5) < 4))
  exact expand_equation y hyeq


end Erdos313Port9Adapter

namespace Erdos313Port9Premises

theorem real_points (B : ℝ) :
    ∃ x : Fin 5 → ℝ, (∀ i, (5 : ℝ) < x i) ∧ B < x 4 ∧
      (2 : ℝ) * (∏ i, x i) =
        9 * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j) + 1 := by
  let u : ℝ := max 1 B
  have hu1 : (1 : ℝ) ≤ u := le_max_left _ _
  have huB : B ≤ u := le_max_right _ _
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  let t : ℝ := 18 + 1 / u
  have ht18 : 18 < t := by
    dsimp [t]
    linarith [one_div_pos.mpr hu0]
  have ht0 : 0 < t := by linarith
  have htinv : 0 < 1 / t ^ 3 := one_div_pos.mpr (pow_pos ht0 3)
  let z : ℝ := (u / 2) * (9 * t + 1 / t ^ 3)
  have hzlow : 81 * u < z := by
    dsimp [z]
    nlinarith [mul_pos hu0 (sub_pos.mpr ht18), mul_pos hu0 htinv]
  have hz5 : 5 < z := by linarith
  have hzB : B < z := by linarith
  have hrel : u * (t - 18) = 1 := by
    dsimp [t]
    field_simp [ne_of_gt hu0]
    ring
  have key : z * (2 * t ^ 4 - 36 * t ^ 3) = 9 * t ^ 4 + 1 := by
    calc
      z * (2 * t ^ 4 - 36 * t ^ 3) =
          (u * (t - 18)) * (9 * t ^ 4 + 1) := by
        dsimp [z]
        field_simp [ne_of_gt ht0]
        ring
      _ = 9 * t ^ 4 + 1 := by rw [hrel, one_mul]
  refine ⟨![t, t, t, t, z], ?_, by simpa using hzB, ?_⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  · have e0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
    have e1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
    have e2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
    have e3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
    have e4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
    simp only [Fin.prod_univ_five, Fin.sum_univ_five, e0, e1, e2, e3, e4]
    simp
    linear_combination key

theorem local_points (q : ℕ) (hq : q.Prime) :
    ∃ x : Fin 5 → ZMod q, (∀ i, x i ≠ 0) ∧
      (2 : ZMod q) * (∏ i, x i) =
        9 * (∑ i : Fin 5, ∏ j ∈ Finset.univ.erase i, x j) + 1 := by
  by_cases hq5 : q = 5
  · subst q
    exact ⟨![4, 1, -1, 2, -2], by decide, by decide⟩
  · let : Fact (1 < q) := ⟨hq.one_lt⟩
    have h5 : (5 : ZMod q) ≠ 0 := by
      intro h
      exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp
        ((ZMod.natCast_eq_zero_iff 5 q).mp h))
    refine ⟨![5, 1, -1, 1, -1], ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [h5]
    · have e0 : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
      have e1 : (Finset.univ.erase (1 : Fin 5)) = {0, 2, 3, 4} := by decide
      have e2 : (Finset.univ.erase (2 : Fin 5)) = {0, 1, 3, 4} := by decide
      have e3 : (Finset.univ.erase (3 : Fin 5)) = {0, 1, 2, 4} := by decide
      have e4 : (Finset.univ.erase (4 : Fin 5)) = {0, 1, 2, 3} := by decide
      simp only [Fin.prod_univ_five, Fin.sum_univ_five, e0, e1, e2, e3, e4]
      simp
      ring

end Erdos313Port9Premises

theorem OMA.disproof : ¬ (Erdos313Port9Statement.H2) := by
  intro h
  obtain ⟨x, hx, hp, habove, hfill⟩ :=
    h 9 2 5 (by decide) (by decide) (by decide) (by decide)
      Erdos313Port9Premises.real_points Erdos313Port9Premises.local_points
  exact Erdos313Port9Adapter.no_fin5_port x hx hp habove hfill

#print axioms Erdos313Port9.port9_computation
#print axioms Erdos313Port9.no_five_prime_port_expanded
#print axioms Erdos313Port9Adapter.no_fin5_port
#print axioms Erdos313Port9Premises.real_points
#print axioms Erdos313Port9Premises.local_points
#print axioms OMA.disproof
