import OMAReductions.R_oeis_a225057_R1
import Mathlib.NumberTheory.LucasPrimality

namespace SixPowers

open OMA.S_oeis_a225057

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

def onePower (p a e : ℕ) := modPower p 192 a e % p == 1 % p

theorem onePower_iff (p a e : ℕ) (h : e < 2^192) :
    onePower p a e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← modPower_cast p 192 a e h]
  simpa [onePower] using (ZMod.natCast_eq_natCast_iff' (modPower p 192 a e) 1 p).symm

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

theorem certify {p : ℕ} (a : ℕ) (f : List ℕ) (hf : AllPrime f)
    (valid : f.prod = p-1 ∧ p < 2^192 ∧ onePower p a (p-1) = true ∧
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



def Good (n : ℕ) := ∃ p : ℕ, p.Prime ∧ (p*6^n-1).Prime ∧ (p*6^n+1).Prime
def Covered (n : ℕ) := ∀ j, 1 ≤ j → j ≤ n → Good j

theorem start : Covered 0 := by intro j h h'; omega

theorem extend {n p lo hi : ℕ} (prev : Covered n) (hp : p.Prime)
    (hl : lo.Prime) (hr : hi.Prime)
    (eqs : lo = p*6^(n+1)-1 ∧ hi = p*6^(n+1)+1 := by decide) : Covered (n+1) := by
  intro j hj hle
  by_cases he : j = n+1
  · subst j
    exact ⟨p,hp,eqs.1 ▸ hl,eqs.2 ▸ hr⟩
  · exact prev j hj (by omega)


theorem p2 : Nat.Prime 2 := by norm_num

theorem p11 : Nat.Prime 11 := by norm_num

theorem p13 : Nat.Prime 13 := by norm_num

theorem covered1 : Covered 1 := extend start p2 p11 p13

theorem p71 : Nat.Prime 71 := by norm_num

theorem p73 : Nat.Prime 73 := by norm_num

theorem covered2 : Covered 2 := extend covered1 p2 p71 p73

theorem p431 : Nat.Prime 431 := by norm_num

theorem p433 : Nat.Prime 433 := by norm_num

theorem covered3 : Covered 3 := extend covered2 p2 p431 p433

theorem p2591 : Nat.Prime 2591 := by norm_num

theorem p2593 : Nat.Prime 2593 := by norm_num

theorem covered4 : Covered 4 := extend covered3 p2 p2591 p2593

theorem p47 : Nat.Prime 47 := by norm_num

theorem p227 : Nat.Prime 227 := by norm_num

theorem p5 : Nat.Prime 5 := by norm_num

theorem p7 : Nat.Prime 7 := by norm_num

theorem p23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p365471 : Nat.Prime 365471 :=
  certify 13 [2, 5, 7, 23, 227] ⟨p2,p5,p7,p23,p227,trivial⟩

theorem p3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p365473 : Nat.Prime 365473 :=
  certify 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 47] ⟨p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p47,trivial⟩

theorem covered5 : Covered 5 := extend covered4 p47 p365471 p365473

theorem p1489 : Nat.Prime 1489 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p139967 : Nat.Prime 139967 :=
  certify 5 [2, 47, 1489] ⟨p2,p47,p1489,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p139969 : Nat.Prime 139969 :=
  certify 13 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3] ⟨p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,trivial⟩

theorem covered6 : Covered 6 := extend covered5 p3 p139967 p139969

theorem p53 : Nat.Prime 53 := by norm_num

theorem p19 : Nat.Prime 19 := by norm_num

theorem p83 : Nat.Prime 83 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p97609 : Nat.Prime 97609 :=
  certify 17 [2, 2, 2, 3, 7, 7, 83] ⟨p2,p2,p2,p3,p7,p7,p83,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p390437 : Nat.Prime 390437 :=
  certify 2 [2, 2, 97609] ⟨p2,p2,p97609,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14836607 : Nat.Prime 14836607 :=
  certify 5 [2, 19, 390437] ⟨p2,p19,p390437,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14836609 : Nat.Prime 14836609 :=
  certify 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 53] ⟨p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p53,trivial⟩

theorem covered7 : Covered 7 := extend covered6 p53 p14836607 p14836609

theorem p677 : Nat.Prime 677 := by norm_num

theorem p193 : Nat.Prime 193 := by norm_num

theorem p2819 : Nat.Prime 2819 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1137100031 : Nat.Prime 1137100031 :=
  certify 7 [2, 5, 11, 19, 193, 2819] ⟨p2,p5,p11,p19,p193,p2819,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1137100033 : Nat.Prime 1137100033 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 677] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p677,trivial⟩

theorem covered8 : Covered 8 := extend covered7 p677 p1137100031 p1137100033

theorem p823 : Nat.Prime 823 := by norm_num

theorem p43 : Nat.Prime 43 := by norm_num

theorem p151 : Nat.Prime 151 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p428539 : Nat.Prime 428539 :=
  certify 2 [2, 3, 11, 43, 151] ⟨p2,p3,p11,p43,p151,trivial⟩

theorem p9677 : Nat.Prime 9677 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p8293943807 : Nat.Prime 8293943807 :=
  certify 5 [2, 9677, 428539] ⟨p2,p9677,p428539,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p8293943809 : Nat.Prime 8293943809 :=
  certify 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 823] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p823,trivial⟩

theorem covered9 : Covered 9 := extend covered8 p823 p8293943807 p8293943809

theorem p5003 : Nat.Prime 5003 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p150091 : Nat.Prime 150091 :=
  certify 10 [2, 3, 5, 5003] ⟨p2,p3,p5,p5003,trivial⟩

theorem p59 : Nat.Prime 59 := by norm_num

theorem p31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13725821951 : Nat.Prime 13725821951 :=
  certify 7 [2, 5, 5, 31, 59, 150091] ⟨p2,p5,p5,p31,p59,p150091,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13725821953 : Nat.Prime 13725821953 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 227] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p227,trivial⟩

theorem covered10 : Covered 10 := extend covered9 p227 p13725821951 p13725821953

theorem p1907 : Nat.Prime 1907 := by norm_num

theorem p2333 : Nat.Prime 2333 := by norm_num

theorem p239 : Nat.Prime 239 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p22303481 : Nat.Prime 22303481 :=
  certify 3 [2, 2, 2, 5, 239, 2333] ⟨p2,p2,p2,p5,p239,p2333,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p133820887 : Nat.Prime 133820887 :=
  certify 5 [2, 3, 22303481] ⟨p2,p3,p22303481,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p691853985791 : Nat.Prime 691853985791 :=
  certify 13 [2, 5, 11, 47, 133820887] ⟨p2,p5,p11,p47,p133820887,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p691853985793 : Nat.Prime 691853985793 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1907] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p1907,trivial⟩

theorem covered11 : Covered 11 := extend covered10 p1907 p691853985791 p691853985793

theorem p1103 : Nat.Prime 1103 := by norm_num

theorem p1327 : Nat.Prime 1327 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p23887 : Nat.Prime 23887 :=
  certify 3 [2, 3, 3, 1327] ⟨p2,p3,p3,p1327,trivial⟩

theorem p79 : Nat.Prime 79 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p588766777 : Nat.Prime 588766777 :=
  certify 5 [2, 2, 2, 3, 13, 79, 23887] ⟨p2,p2,p2,p3,p13,p79,p23887,trivial⟩

theorem p2039 : Nat.Prime 2039 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2400990916607 : Nat.Prime 2400990916607 :=
  certify 5 [2, 2039, 588766777] ⟨p2,p2039,p588766777,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2400990916609 : Nat.Prime 2400990916609 :=
  certify 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1103] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p1103,trivial⟩

theorem covered12 : Covered 12 := extend covered11 p1103 p2400990916607 p2400990916609

theorem p17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p71209 : Nat.Prime 71209 :=
  certify 7 [2, 2, 2, 3, 3, 23, 43] ⟨p2,p2,p2,p3,p3,p23,p43,trivial⟩

theorem p331 : Nat.Prime 331 := by norm_num

theorem p157 : Nat.Prime 157 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p311803 : Nat.Prime 311803 :=
  certify 2 [2, 3, 157, 331] ⟨p2,p3,p157,p331,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p222031798271 : Nat.Prime 222031798271 :=
  certify 23 [2, 5, 71209, 311803] ⟨p2,p5,p71209,p311803,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p222031798273 : Nat.Prime 222031798273 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p17,trivial⟩

theorem covered13 : Covered 13 := extend covered12 p17 p222031798271 p222031798273

theorem p163 : Nat.Prime 163 := by norm_num

theorem p877 : Nat.Prime 877 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14033 : Nat.Prime 14033 :=
  certify 3 [2, 2, 2, 2, 877] ⟨p2,p2,p2,p2,p877,trivial⟩

theorem p101 : Nat.Prime 101 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5669333 : Nat.Prime 5669333 :=
  certify 2 [2, 2, 101, 14033] ⟨p2,p2,p101,p14033,trivial⟩

theorem p149 : Nat.Prime 149 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13411 : Nat.Prime 13411 :=
  certify 2 [2, 3, 3, 5, 149] ⟨p2,p3,p3,p5,p149,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p160933 : Nat.Prime 160933 :=
  certify 2 [2, 2, 3, 13411] ⟨p2,p2,p3,p13411,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p12773358747647 : Nat.Prime 12773358747647 :=
  certify 5 [2, 7, 160933, 5669333] ⟨p2,p7,p160933,p5669333,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p12773358747649 : Nat.Prime 12773358747649 :=
  certify 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 163] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p163,trivial⟩

theorem covered14 : Covered 14 := extend covered13 p163 p12773358747647 p12773358747649

theorem p2693 : Nat.Prime 2693 := by norm_num

theorem p773 : Nat.Prime 773 := by norm_num

theorem p41 : Nat.Prime 41 := by norm_num

theorem p1109 : Nat.Prime 1109 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p59887 : Nat.Prime 59887 :=
  certify 3 [2, 3, 3, 3, 1109] ⟨p2,p3,p3,p3,p1109,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13654237 : Nat.Prime 13654237 :=
  certify 2 [2, 2, 3, 19, 59887] ⟨p2,p2,p3,p19,p59887,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1266208163463167 : Nat.Prime 1266208163463167 :=
  certify 7 [2, 7, 11, 19, 41, 773, 13654237] ⟨p2,p7,p11,p19,p41,p773,p13654237,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1266208163463169 : Nat.Prime 1266208163463169 :=
  certify 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2693] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2693,trivial⟩

theorem covered15 : Covered 15 := extend covered14 p2693 p1266208163463167 p1266208163463169

theorem p1213 : Nat.Prime 1213 := by norm_num

theorem p977 : Nat.Prime 977 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p64483 : Nat.Prime 64483 :=
  certify 2 [2, 3, 11, 977] ⟨p2,p3,p11,p977,trivial⟩

theorem p97 : Nat.Prime 97 := by norm_num

theorem p617 : Nat.Prime 617 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p65355109 : Nat.Prime 65355109 :=
  certify 2 [2, 2, 3, 7, 13, 97, 617] ⟨p2,p2,p3,p7,p13,p97,p617,trivial⟩

theorem p29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3790596323 : Nat.Prime 3790596323 :=
  certify 2 [2, 29, 65355109] ⟨p2,p29,p65355109,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3422006317744127 : Nat.Prime 3422006317744127 :=
  certify 5 [2, 7, 64483, 3790596323] ⟨p2,p7,p64483,p3790596323,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3422006317744129 : Nat.Prime 3422006317744129 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1213] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p1213,trivial⟩

theorem covered16 : Covered 16 := extend covered15 p1213 p3422006317744127 p3422006317744129

theorem p277 : Nat.Prime 277 := by norm_num

theorem p173 : Nat.Prime 173 := by norm_num

theorem p349 : Nat.Prime 349 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3503263 : Nat.Prime 3503263 :=
  certify 3 [2, 3, 7, 239, 349] ⟨p2,p3,p7,p239,p349,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1212128999 : Nat.Prime 1212128999 :=
  certify 7 [2, 173, 3503263] ⟨p2,p173,p3503263,trivial⟩

theorem p2803 : Nat.Prime 2803 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p468868466619187 : Nat.Prime 468868466619187 :=
  certify 2 [2, 3, 23, 2803, 1212128999] ⟨p2,p3,p23,p2803,p1212128999,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4688684666191871 : Nat.Prime 4688684666191871 :=
  certify 11 [2, 5, 468868466619187] ⟨p2,p5,p468868466619187,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4688684666191873 : Nat.Prime 4688684666191873 :=
  certify 10 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 277] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p277,trivial⟩

theorem covered17 : Covered 17 := extend covered16 p277 p4688684666191871 p4688684666191873

theorem p2767 : Nat.Prime 2767 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p51871 : Nat.Prime 51871 :=
  certify 7 [2, 3, 5, 7, 13, 19] ⟨p2,p3,p5,p7,p13,p19,trivial⟩

theorem p2441 : Nat.Prime 2441 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p102523 : Nat.Prime 102523 :=
  certify 2 [2, 3, 7, 2441] ⟨p2,p3,p7,p2441,trivial⟩

theorem p5279 : Nat.Prime 5279 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p281016400101507071 : Nat.Prime 281016400101507071 :=
  certify 7 [2, 5, 7, 11, 13, 5279, 51871, 102523] ⟨p2,p5,p7,p11,p13,p5279,p51871,p102523,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p281016400101507073 : Nat.Prime 281016400101507073 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2767] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2767,trivial⟩

theorem covered18 : Covered 18 := extend covered17 p2767 p281016400101507071 p281016400101507073

theorem p887 : Nat.Prime 887 := by norm_num

theorem p1753 : Nat.Prime 1753 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p210361 : Nat.Prime 210361 :=
  certify 13 [2, 2, 2, 3, 5, 1753] ⟨p2,p2,p2,p3,p5,p1753,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p25537 : Nat.Prime 25537 :=
  certify 10 [2, 2, 2, 2, 2, 2, 3, 7, 19] ⟨p2,p2,p2,p2,p2,p2,p3,p7,p19,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p255371 : Nat.Prime 255371 :=
  certify 6 [2, 5, 25537] ⟨p2,p5,p25537,trivial⟩

theorem p89 : Nat.Prime 89 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p540502089389309951 : Nat.Prime 540502089389309951 :=
  certify 7 [2, 5, 5, 7, 17, 19, 89, 210361, 255371] ⟨p2,p5,p5,p7,p17,p19,p89,p210361,p255371,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p540502089389309953 : Nat.Prime 540502089389309953 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 887] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p887,trivial⟩

theorem covered19 : Covered 19 := extend covered18 p887 p540502089389309951 p540502089389309953

theorem p8353 : Nat.Prime 8353 := by norm_num

theorem p1831 : Nat.Prime 1831 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p17713 : Nat.Prime 17713 :=
  certify 7 [2, 2, 2, 2, 3, 3, 3, 41] ⟨p2,p2,p2,p2,p3,p3,p3,p41,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p106279 : Nat.Prime 106279 :=
  certify 3 [2, 3, 17713] ⟨p2,p3,p17713,trivial⟩

theorem p113 : Nat.Prime 113 := by norm_num

theorem p109 : Nat.Prime 109 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p221707 : Nat.Prime 221707 :=
  certify 2 [2, 3, 3, 109, 113] ⟨p2,p3,p3,p109,p113,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p22478909533363 : Nat.Prime 22478909533363 :=
  certify 2 [2, 3, 3, 53, 106279, 221707] ⟨p2,p3,p3,p53,p106279,p221707,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p30539891449846038527 : Nat.Prime 30539891449846038527 :=
  certify 5 [2, 7, 53, 1831, 22478909533363] ⟨p2,p7,p53,p1831,p22478909533363,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p30539891449846038529 : Nat.Prime 30539891449846038529 :=
  certify 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8353] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p8353,trivial⟩

theorem covered20 : Covered 20 := extend covered19 p8353 p30539891449846038527 p30539891449846038529

theorem p1013 : Nat.Prime 1013 := by norm_num

theorem p137 : Nat.Prime 137 := by norm_num

theorem p3229 : Nat.Prime 3229 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6193223 : Nat.Prime 6193223 :=
  certify 5 [2, 7, 137, 3229] ⟨p2,p7,p137,p3229,trivial⟩

theorem p269 : Nat.Prime 269 := by norm_num

theorem p389 : Nat.Prime 389 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p42013 : Nat.Prime 42013 :=
  certify 6 [2, 2, 3, 3, 3, 389] ⟨p2,p2,p3,p3,p3,p389,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1932599 : Nat.Prime 1932599 :=
  certify 7 [2, 23, 42013] ⟨p2,p23,p42013,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p22222130998702768127 : Nat.Prime 22222130998702768127 :=
  certify 5 [2, 7, 17, 29, 269, 1932599, 6193223] ⟨p2,p7,p17,p29,p269,p1932599,p6193223,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p22222130998702768129 : Nat.Prime 22222130998702768129 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1013] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p1013,trivial⟩

theorem covered21 : Covered 21 := extend covered20 p1013 p22222130998702768127 p22222130998702768129

theorem p5623 : Nat.Prime 5623 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p67477 : Nat.Prime 67477 :=
  certify 2 [2, 2, 3, 5623] ⟨p2,p2,p3,p5623,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1079633 : Nat.Prime 1079633 :=
  certify 3 [2, 2, 2, 2, 67477] ⟨p2,p2,p2,p2,p67477,trivial⟩

theorem p229 : Nat.Prime 229 := by norm_num

theorem p2423 : Nat.Prime 2423 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2505383 : Nat.Prime 2505383 :=
  certify 5 [2, 11, 47, 2423] ⟨p2,p11,p47,p2423,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p886905583 : Nat.Prime 886905583 :=
  certify 6 [2, 3, 59, 2505383] ⟨p2,p3,p59,p2505383,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p812405514029 : Nat.Prime 812405514029 :=
  certify 2 [2, 2, 229, 886905583] ⟨p2,p2,p229,p886905583,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1624811028059 : Nat.Prime 1624811028059 :=
  certify 2 [2, 812405514029] ⟨p2,p812405514029,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p101743577070072496127 : Nat.Prime 101743577070072496127 :=
  certify 5 [2, 29, 1079633, 1624811028059] ⟨p2,p29,p1079633,p1624811028059,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p101743577070072496129 : Nat.Prime 101743577070072496129 :=
  certify 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 773] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p773,trivial⟩

theorem covered22 : Covered 22 := extend covered21 p773 p101743577070072496127 p101743577070072496129

theorem p6967 : Nat.Prime 6967 := by norm_num

theorem p1123 : Nat.Prime 1123 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p19267 : Nat.Prime 19267 :=
  certify 3 [2, 3, 13, 13, 19] ⟨p2,p3,p13,p13,p19,trivial⟩

theorem p593 : Nat.Prime 593 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p12497 : Nat.Prime 12497 :=
  certify 3 [2, 2, 2, 2, 11, 71] ⟨p2,p2,p2,p2,p11,p71,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p224947 : Nat.Prime 224947 :=
  certify 2 [2, 3, 3, 12497] ⟨p2,p3,p3,p12497,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p35091733 : Nat.Prime 35091733 :=
  certify 2 [2, 2, 3, 13, 224947] ⟨p2,p2,p3,p13,p224947,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3298622903 : Nat.Prime 3298622903 :=
  certify 5 [2, 47, 35091733] ⟨p2,p47,p35091733,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5502050464014450819071 : Nat.Prime 5502050464014450819071 :=
  certify 7 [2, 5, 13, 593, 1123, 19267, 3298622903] ⟨p2,p5,p13,p593,p1123,p19267,p3298622903,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5502050464014450819073 : Nat.Prime 5502050464014450819073 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6967] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p6967,trivial⟩

theorem covered23 : Covered 23 := extend covered22 p6967 p5502050464014450819071 p5502050464014450819073

theorem p1423 : Nat.Prime 1423 := by norm_num

theorem p503 : Nat.Prime 503 := by norm_num

theorem p4651 : Nat.Prime 4651 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1106939 : Nat.Prime 1106939 :=
  certify 2 [2, 7, 17, 4651] ⟨p2,p7,p17,p4651,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1418701727717 : Nat.Prime 1418701727717 :=
  certify 2 [2, 2, 7, 7, 13, 503, 1106939] ⟨p2,p2,p7,p7,p13,p503,p1106939,trivial⟩

theorem p67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p20771 : Nat.Prime 20771 :=
  certify 2 [2, 5, 31, 67] ⟨p2,p5,p31,p67,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p28290103 : Nat.Prime 28290103 :=
  certify 5 [2, 3, 227, 20771] ⟨p2,p3,p227,p20771,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p339481237 : Nat.Prime 339481237 :=
  certify 2 [2, 2, 3, 28290103] ⟨p2,p2,p3,p28290103,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6742716644431660843007 : Nat.Prime 6742716644431660843007 :=
  certify 5 [2, 7, 339481237, 1418701727717] ⟨p2,p7,p339481237,p1418701727717,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6742716644431660843009 : Nat.Prime 6742716644431660843009 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1423] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p1423,trivial⟩

theorem covered24 : Covered 24 := extend covered23 p1423 p6742716644431660843007 p6742716644431660843009

theorem p211 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p127867 : Nat.Prime 127867 :=
  certify 2 [2, 3, 101, 211] ⟨p2,p3,p101,p211,trivial⟩

theorem p487 : Nat.Prime 487 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1597361 : Nat.Prime 1597361 :=
  certify 3 [2, 2, 2, 2, 5, 41, 487] ⟨p2,p2,p2,p2,p5,p41,p487,trivial⟩

theorem p9433 : Nat.Prime 9433 := by norm_num

theorem p1087 : Nat.Prime 1087 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2391401 : Nat.Prime 2391401 :=
  certify 3 [2, 2, 2, 5, 5, 11, 1087] ⟨p2,p2,p2,p5,p5,p11,p1087,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45116171267 : Nat.Prime 45116171267 :=
  certify 2 [2, 9433, 2391401] ⟨p2,p9433,p2391401,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p288267249804905549 : Nat.Prime 288267249804905549 :=
  certify 2 [2, 2, 1597361, 45116171267] ⟨p2,p2,p1597361,p45116171267,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p73719736861607715667967 : Nat.Prime 73719736861607715667967 :=
  certify 5 [2, 127867, 288267249804905549] ⟨p2,p127867,p288267249804905549,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p73719736861607715667969 : Nat.Prime 73719736861607715667969 :=
  certify 14 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2593] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2593,trivial⟩

theorem covered25 : Covered 25 := extend covered24 p2593 p73719736861607715667967 p73719736861607715667969

theorem p9643 : Nat.Prime 9643 := by norm_num

theorem p1777 : Nat.Prime 1777 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p373171 : Nat.Prime 373171 :=
  certify 3 [2, 3, 5, 7, 1777] ⟨p2,p3,p5,p7,p1777,trivial⟩

theorem p9319 : Nat.Prime 9319 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p391399 : Nat.Prime 391399 :=
  certify 6 [2, 3, 7, 9319] ⟨p2,p3,p7,p9319,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p12880158293 : Nat.Prime 12880158293 :=
  certify 2 [2, 2, 19, 433, 391399] ⟨p2,p2,p19,p433,p391399,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p672910217049994421 : Nat.Prime 672910217049994421 :=
  certify 2 [2, 2, 5, 7, 373171, 12880158293] ⟨p2,p2,p5,p7,p373171,p12880158293,trivial⟩

theorem p4831 : Nat.Prime 4831 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1644919604835672662212607 : Nat.Prime 1644919604835672662212607 :=
  certify 5 [2, 11, 23, 4831, 672910217049994421] ⟨p2,p11,p23,p4831,p672910217049994421,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1644919604835672662212609 : Nat.Prime 1644919604835672662212609 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9643] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p9643,trivial⟩

theorem covered26 : Covered 26 := extend covered25 p9643 p1644919604835672662212607 p1644919604835672662212609

theorem p1409 : Nat.Prime 1409 := by norm_num

theorem p2477 : Nat.Prime 2477 := by norm_num

theorem p191 : Nat.Prime 191 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p209314837583 : Nat.Prime 209314837583 :=
  certify 5 [2, 157, 191, 1409, 2477] ⟨p2,p157,p191,p1409,p2477,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p215833 : Nat.Prime 215833 :=
  certify 5 [2, 2, 2, 3, 17, 23, 23] ⟨p2,p2,p2,p3,p17,p23,p23,trivial⟩

theorem p223 : Nat.Prime 223 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p160687987945162672177151 : Nat.Prime 160687987945162672177151 :=
  certify 11 [2, 5, 5, 11, 29, 223, 215833, 209314837583] ⟨p2,p5,p5,p11,p29,p223,p215833,p209314837583,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p160687987945162672177153 : Nat.Prime 160687987945162672177153 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 157] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p157,trivial⟩

theorem covered27 : Covered 27 := extend covered26 p157 p160687987945162672177151 p160687987945162672177153

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p18013 : Nat.Prime 18013 :=
  certify 2 [2, 2, 3, 19, 79] ⟨p2,p2,p3,p19,p79,trivial⟩

theorem p947 : Nat.Prime 947 := by norm_num

theorem p641 : Nat.Prime 641 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p15193 : Nat.Prime 15193 :=
  certify 5 [2, 2, 2, 3, 3, 211] ⟨p2,p2,p2,p3,p3,p211,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p60773 : Nat.Prime 60773 :=
  certify 2 [2, 2, 15193] ⟨p2,p2,p15193,trivial⟩

theorem p103 : Nat.Prime 103 := by norm_num

theorem p107 : Nat.Prime 107 := by norm_num

theorem p127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p27179 : Nat.Prime 27179 :=
  certify 2 [2, 107, 127] ⟨p2,p107,p127,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p326149 : Nat.Prime 326149 :=
  certify 6 [2, 2, 3, 27179] ⟨p2,p2,p3,p27179,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p195689401 : Nat.Prime 195689401 :=
  certify 7 [2, 2, 2, 3, 5, 5, 326149] ⟨p2,p2,p2,p3,p5,p5,p326149,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p32977864094929251919 : Nat.Prime 32977864094929251919 :=
  certify 3 [2, 3, 7, 103, 641, 60773, 195689401] ⟨p2,p3,p7,p103,p641,p60773,p195689401,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p110616792109154721551351807 : Nat.Prime 110616792109154721551351807 :=
  certify 5 [2, 7, 11, 23, 947, 32977864094929251919] ⟨p2,p7,p11,p23,p947,p32977864094929251919,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p110616792109154721551351809 : Nat.Prime 110616792109154721551351809 :=
  certify 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18013] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p18013,trivial⟩

theorem covered28 : Covered 28 := extend covered27 p18013 p110616792109154721551351807 p110616792109154721551351809

theorem p263 : Nat.Prime 263 := by norm_num

theorem p4817 : Nat.Prime 4817 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p22928921 : Nat.Prime 22928921 :=
  certify 21 [2, 2, 2, 5, 7, 17, 4817] ⟨p2,p2,p2,p5,p7,p17,p4817,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45857843 : Nat.Prime 45857843 :=
  certify 2 [2, 22928921] ⟨p2,p22928921,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p340448626433 : Nat.Prime 340448626433 :=
  certify 3 [2, 2, 2, 2, 2, 2, 2, 2, 29, 45857843] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p29,p45857843,trivial⟩

theorem p8731 : Nat.Prime 8731 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p24136350493978566761 : Nat.Prime 24136350493978566761 :=
  certify 3 [2, 2, 2, 5, 7, 29, 8731, 340448626433] ⟨p2,p2,p2,p5,p7,p29,p8731,p340448626433,trivial⟩

theorem p1019 : Nat.Prime 1019 := by norm_num

theorem p197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p9690406814425478854606847 : Nat.Prime 9690406814425478854606847 :=
  certify 5 [2, 197, 1019, 24136350493978566761] ⟨p2,p197,p1019,p24136350493978566761,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p9690406814425478854606849 : Nat.Prime 9690406814425478854606849 :=
  certify 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 263] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p263,trivial⟩

theorem covered29 : Covered 29 := extend covered28 p263 p9690406814425478854606847 p9690406814425478854606849

theorem p2137 : Nat.Prime 2137 := by norm_num

theorem p643 : Nat.Prime 643 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p703919107 : Nat.Prime 703919107 :=
  certify 2 [2, 3, 3, 3, 11, 19, 97, 643] ⟨p2,p3,p3,p3,p11,p19,p97,p643,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p19912463698817 : Nat.Prime 19912463698817 :=
  certify 3 [2, 2, 2, 2, 2, 2, 2, 13, 17, 703919107] ⟨p2,p2,p2,p2,p2,p2,p2,p13,p17,p703919107,trivial⟩

theorem p373 : Nat.Prime 373 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1201061 : Nat.Prime 1201061 :=
  certify 2 [2, 2, 5, 7, 23, 373] ⟨p2,p2,p5,p7,p23,p373,trivial⟩

theorem p6719 : Nat.Prime 6719 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p964152992741239154758819 : Nat.Prime 964152992741239154758819 :=
  certify 10 [2, 3, 6719, 1201061, 19912463698817] ⟨p2,p3,p6719,p1201061,p19912463698817,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p472434966443207185831821311 : Nat.Prime 472434966443207185831821311 :=
  certify 7 [2, 5, 7, 7, 964152992741239154758819] ⟨p2,p5,p7,p7,p964152992741239154758819,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p472434966443207185831821313 : Nat.Prime 472434966443207185831821313 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2137] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2137,trivial⟩

theorem covered30 : Covered 30 := extend covered29 p2137 p472434966443207185831821311 p472434966443207185831821313

theorem p2837 : Nat.Prime 2837 := by norm_num

theorem p491 : Nat.Prime 491 := by norm_num

theorem p811 : Nat.Prime 811 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p61637 : Nat.Prime 61637 :=
  certify 2 [2, 2, 19, 811] ⟨p2,p2,p19,p811,trivial⟩

theorem p1447 : Nat.Prime 1447 := by norm_num

theorem p2711 : Nat.Prime 2711 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p28001 : Nat.Prime 28001 :=
  certify 3 [2, 2, 2, 2, 2, 5, 5, 5, 7] ⟨p2,p2,p2,p2,p2,p5,p5,p5,p7,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p56003 : Nat.Prime 56003 :=
  certify 2 [2, 28001] ⟨p2,p28001,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1344073 : Nat.Prime 1344073 :=
  certify 5 [2, 2, 2, 3, 56003] ⟨p2,p2,p2,p3,p56003,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p766419605190697193109977 : Nat.Prime 766419605190697193109977 :=
  certify 3 [2, 2, 2, 7, 23, 1447, 1831, 2711, 61637, 1344073] ⟨p2,p2,p2,p7,p23,p1447,p1831,p2711,p61637,p1344073,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3763120261486323218169987071 : Nat.Prime 3763120261486323218169987071 :=
  certify 7 [2, 5, 491, 766419605190697193109977] ⟨p2,p5,p491,p766419605190697193109977,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3763120261486323218169987073 : Nat.Prime 3763120261486323218169987073 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2837] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2837,trivial⟩

theorem covered31 : Covered 31 := extend covered30 p2837 p3763120261486323218169987071 p3763120261486323218169987073

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p73141 : Nat.Prime 73141 :=
  certify 7 [2, 2, 3, 5, 23, 53] ⟨p2,p2,p3,p5,p23,p53,trivial⟩

theorem p3797 : Nat.Prime 3797 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p189851 : Nat.Prime 189851 :=
  certify 2 [2, 5, 5, 3797] ⟨p2,p5,p5,p3797,trivial⟩

theorem p37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p379322299 : Nat.Prime 379322299 :=
  certify 2 [2, 3, 3, 3, 37, 189851] ⟨p2,p3,p3,p3,p37,p189851,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6583391 : Nat.Prime 6583391 :=
  certify 11 [2, 5, 11, 97, 617] ⟨p2,p5,p11,p97,p617,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p851576738764264894629937151 : Nat.Prime 851576738764264894629937151 :=
  certify 7 [2, 5, 5, 7, 7, 11, 173, 73141, 6583391, 379322299] ⟨p2,p5,p5,p7,p7,p11,p173,p73141,p6583391,p379322299,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p851576738764264894629937153 : Nat.Prime 851576738764264894629937153 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 107] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p107,trivial⟩

theorem covered32 : Covered 32 := extend covered31 p107 p851576738764264894629937151 p851576738764264894629937153

theorem p3467 : Nat.Prime 3467 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p7153961 : Nat.Prime 7153961 :=
  certify 3 [2, 2, 2, 5, 11, 71, 229] ⟨p2,p2,p2,p5,p11,p71,p229,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p128771299 : Nat.Prime 128771299 :=
  certify 3 [2, 3, 3, 7153961] ⟨p2,p3,p3,p7153961,trivial⟩

theorem p9007 : Nat.Prime 9007 := by norm_num

theorem p563 : Nat.Prime 563 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p249973 : Nat.Prime 249973 :=
  certify 5 [2, 2, 3, 37, 563] ⟨p2,p2,p3,p37,p563,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6498298109 : Nat.Prime 6498298109 :=
  certify 2 [2, 2, 67, 97, 249973] ⟨p2,p2,p67,p97,p249973,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3015210322577 : Nat.Prime 3015210322577 :=
  certify 5 [2, 2, 2, 2, 29, 6498298109] ⟨p2,p2,p2,p2,p29,p6498298109,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14274005667079519 : Nat.Prime 14274005667079519 :=
  certify 3 [2, 3, 3, 263, 3015210322577] ⟨p2,p3,p3,p263,p3015210322577,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p165556068409105031197121052671 : Nat.Prime 165556068409105031197121052671 :=
  certify 7 [2, 5, 9007, 128771299, 14274005667079519] ⟨p2,p5,p9007,p128771299,p14274005667079519,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p165556068409105031197121052673 : Nat.Prime 165556068409105031197121052673 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3467] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3467,trivial⟩

theorem covered33 : Covered 33 := extend covered32 p3467 p165556068409105031197121052671 p165556068409105031197121052673

theorem p11393 : Nat.Prime 11393 := by norm_num

theorem p7603 : Nat.Prime 7603 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p91237 : Nat.Prime 91237 :=
  certify 6 [2, 2, 3, 7603] ⟨p2,p2,p3,p7603,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p72421 : Nat.Prime 72421 :=
  certify 6 [2, 2, 3, 5, 17, 71] ⟨p2,p2,p3,p5,p17,p71,trivial⟩

theorem p307 : Nat.Prime 307 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13183 : Nat.Prime 13183 :=
  certify 3 [2, 3, 13, 13, 13] ⟨p2,p3,p13,p13,p13,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1344667 : Nat.Prime 1344667 :=
  certify 2 [2, 3, 17, 13183] ⟨p2,p3,p17,p13183,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14070595489 : Nat.Prime 14070595489 :=
  certify 7 [2, 2, 2, 2, 2, 3, 109, 1344667] ⟨p2,p2,p2,p2,p2,p3,p109,p1344667,trivial⟩

theorem p1151 : Nat.Prime 1151 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p69061 : Nat.Prime 69061 :=
  certify 2 [2, 2, 3, 5, 1151] ⟨p2,p2,p3,p5,p1151,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p414367 : Nat.Prime 414367 :=
  certify 5 [2, 3, 69061] ⟨p2,p3,p69061,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p34982342645942779 : Nat.Prime 34982342645942779 :=
  certify 14 [2, 3, 414367, 14070595489] ⟨p2,p3,p414367,p14070595489,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3264228936922296429931583766527 : Nat.Prime 3264228936922296429931583766527 :=
  certify 5 [2, 23, 307, 72421, 91237, 34982342645942779] ⟨p2,p23,p307,p72421,p91237,p34982342645942779,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3264228936922296429931583766529 : Nat.Prime 3264228936922296429931583766529 :=
  certify 11 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 11393] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p11393,trivial⟩

theorem covered34 : Covered 34 := extend covered33 p11393 p3264228936922296429931583766527 p3264228936922296429931583766529

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p434011 : Nat.Prime 434011 :=
  certify 7 [2, 3, 5, 17, 23, 37] ⟨p2,p3,p5,p17,p23,p37,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p85934179 : Nat.Prime 85934179 :=
  certify 2 [2, 3, 3, 11, 434011] ⟨p2,p3,p3,p11,p434011,trivial⟩

theorem p199 : Nat.Prime 199 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p23827 : Nat.Prime 23827 :=
  certify 2 [2, 3, 11, 19, 19] ⟨p2,p3,p11,p19,p19,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1143697 : Nat.Prime 1143697 :=
  certify 5 [2, 2, 2, 2, 3, 23827] ⟨p2,p2,p2,p2,p3,p23827,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45747881 : Nat.Prime 45747881 :=
  certify 3 [2, 2, 2, 5, 1143697] ⟨p2,p2,p2,p5,p1143697,trivial⟩

theorem p2539 : Nat.Prime 2539 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p787091 : Nat.Prime 787091 :=
  certify 6 [2, 5, 31, 2539] ⟨p2,p5,p31,p2539,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p33057823 : Nat.Prime 33057823 :=
  certify 3 [2, 3, 7, 787091] ⟨p2,p3,p7,p787091,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p29224203595723184047487188991 : Nat.Prime 29224203595723184047487188991 :=
  certify 11 [2, 5, 113, 199, 33057823, 45747881, 85934179] ⟨p2,p5,p113,p199,p33057823,p45747881,p85934179,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p29224203595723184047487188993 : Nat.Prime 29224203595723184047487188993 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p17,trivial⟩

theorem covered35 : Covered 35 := extend covered34 p17 p29224203595723184047487188991 p29224203595723184047487188993

theorem p2777 : Nat.Prime 2777 := by norm_num

theorem p2099 : Nat.Prime 2099 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p37783 : Nat.Prime 37783 :=
  certify 3 [2, 3, 3, 2099] ⟨p2,p3,p3,p2099,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p604529 : Nat.Prime 604529 :=
  certify 3 [2, 2, 2, 2, 37783] ⟨p2,p2,p2,p2,p37783,trivial⟩

theorem p313 : Nat.Prime 313 := by norm_num

theorem p1499 : Nat.Prime 1499 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2201281501 : Nat.Prime 2201281501 :=
  certify 2 [2, 2, 3, 5, 5, 5, 11, 89, 1499] ⟨p2,p2,p3,p5,p5,p5,p11,p89,p1499,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p528325425595545018300649 : Nat.Prime 528325425595545018300649 :=
  certify 17 [2, 2, 2, 3, 3, 79, 223, 313, 604529, 2201281501] ⟨p2,p2,p2,p3,p3,p79,p223,p313,p604529,p2201281501,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p24421 : Nat.Prime 24421 :=
  certify 7 [2, 2, 3, 5, 11, 37] ⟨p2,p2,p3,p5,p11,p37,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p146527 : Nat.Prime 146527 :=
  certify 3 [2, 3, 24421] ⟨p2,p3,p24421,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p28643157665408217211719502528511 : Nat.Prime 28643157665408217211719502528511 :=
  certify 7 [2, 5, 37, 146527, 528325425595545018300649] ⟨p2,p5,p37,p146527,p528325425595545018300649,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p28643157665408217211719502528513 : Nat.Prime 28643157665408217211719502528513 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2777] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2777,trivial⟩

theorem covered36 : Covered 36 := extend covered35 p2777 p28643157665408217211719502528511 p28643157665408217211719502528513

theorem p1031 : Nat.Prime 1031 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p12373 : Nat.Prime 12373 :=
  certify 2 [2, 2, 3, 1031] ⟨p2,p2,p3,p1031,trivial⟩

theorem p613 : Nat.Prime 613 := by norm_num

theorem p1303 : Nat.Prime 1303 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p23962171 : Nat.Prime 23962171 :=
  certify 2 [2, 3, 5, 613, 1303] ⟨p2,p3,p5,p613,p1303,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p21737 : Nat.Prime 21737 :=
  certify 6 [2, 2, 2, 11, 13, 19] ⟨p2,p2,p2,p11,p13,p19,trivial⟩

theorem p2029 : Nat.Prime 2029 := by norm_num

theorem p61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14153 : Nat.Prime 14153 :=
  certify 3 [2, 2, 2, 29, 61] ⟨p2,p2,p2,p29,p61,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p47143 : Nat.Prime 47143 :=
  certify 6 [2, 3, 3, 3, 3, 3, 97] ⟨p2,p3,p3,p3,p3,p3,p97,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p481729142639 : Nat.Prime 481729142639 :=
  certify 19 [2, 19, 19, 14153, 47143] ⟨p2,p19,p19,p14153,p47143,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p15679815002437447336087 : Nat.Prime 15679815002437447336087 :=
  certify 10 [2, 3, 3, 41, 2029, 21737, 481729142639] ⟨p2,p3,p3,p41,p2029,p21737,p481729142639,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p765722268190340377876713154019327 : Nat.Prime 765722268190340377876713154019327 :=
  certify 5 [2, 1019, 23962171, 15679815002437447336087] ⟨p2,p1019,p23962171,p15679815002437447336087,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p765722268190340377876713154019329 : Nat.Prime 765722268190340377876713154019329 :=
  certify 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 12373] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p12373,trivial⟩

theorem covered37 : Covered 37 := extend covered36 p12373 p765722268190340377876713154019327 p765722268190340377876713154019329

theorem p9907 : Nat.Prime 9907 := by norm_num

theorem p967 : Nat.Prime 967 := by norm_num

theorem p4919 : Nat.Prime 4919 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p53685967 : Nat.Prime 53685967 :=
  certify 5 [2, 3, 17, 107, 4919] ⟨p2,p3,p17,p107,p4919,trivial⟩

theorem p673 : Nat.Prime 673 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3937051 : Nat.Prime 3937051 :=
  certify 2 [2, 3, 3, 5, 5, 13, 673] ⟨p2,p3,p3,p5,p5,p13,p673,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p10740275129 : Nat.Prime 10740275129 :=
  certify 3 [2, 2, 2, 11, 31, 3937051] ⟨p2,p2,p2,p11,p31,p3937051,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p38055735705663373039 : Nat.Prime 38055735705663373039 :=
  certify 3 [2, 3, 11, 53685967, 10740275129] ⟨p2,p3,p11,p53685967,p10740275129,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3187243976820718818762329 : Nat.Prime 3187243976820718818762329 :=
  certify 3 [2, 2, 2, 19, 19, 29, 38055735705663373039] ⟨p2,p2,p2,p19,p19,p29,p38055735705663373039,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3678660233231246483613317974720511 : Nat.Prime 3678660233231246483613317974720511 :=
  certify 11 [2, 5, 7, 17, 17, 59, 967, 3187243976820718818762329] ⟨p2,p5,p7,p17,p17,p59,p967,p3187243976820718818762329,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3678660233231246483613317974720513 : Nat.Prime 3678660233231246483613317974720513 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 9907] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p9907,trivial⟩

theorem covered38 : Covered 38 := extend covered37 p9907 p3678660233231246483613317974720511 p3678660233231246483613317974720513

theorem p577 : Nat.Prime 577 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p27697 : Nat.Prime 27697 :=
  certify 5 [2, 2, 2, 2, 3, 577] ⟨p2,p2,p2,p2,p3,p577,trivial⟩

theorem p10181 : Nat.Prime 10181 := by norm_num

theorem p10567 : Nat.Prime 10567 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p929897 : Nat.Prime 929897 :=
  certify 3 [2, 2, 2, 11, 10567] ⟨p2,p2,p2,p11,p10567,trivial⟩

theorem p3187 : Nat.Prime 3187 := by norm_num

theorem p7043 : Nat.Prime 7043 := by norm_num

theorem p4271 : Nat.Prime 4271 := by norm_num

theorem p619 : Nat.Prime 619 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p17333 : Nat.Prime 17333 :=
  certify 2 [2, 2, 7, 619] ⟨p2,p2,p7,p619,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p7550982787 : Nat.Prime 7550982787 :=
  certify 2 [2, 3, 17, 4271, 17333] ⟨p2,p3,p17,p4271,p17333,trivial⟩

theorem p401 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p213258102793052411 : Nat.Prime 213258102793052411 :=
  certify 6 [2, 5, 401, 7043, 7550982787] ⟨p2,p5,p401,p7043,p7550982787,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p61706582707059150412822086168870911 : Nat.Prime 61706582707059150412822086168870911 :=
  certify 21 [2, 5, 7, 137, 3187, 10181, 929897, 213258102793052411] ⟨p2,p5,p7,p137,p3187,p10181,p929897,p213258102793052411,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p61706582707059150412822086168870913 : Nat.Prime 61706582707059150412822086168870913 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 27697] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p27697,trivial⟩

theorem covered39 : Covered 39 := extend covered38 p27697 p61706582707059150412822086168870911 p61706582707059150412822086168870913

theorem p3517 : Nat.Prime 3517 := by norm_num

theorem p911 : Nat.Prime 911 := by norm_num

theorem p2081 : Nat.Prime 2081 := by norm_num

theorem p167 : Nat.Prime 167 := by norm_num

theorem p919 : Nat.Prime 919 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p709469 : Nat.Prime 709469 :=
  certify 2 [2, 2, 193, 919] ⟨p2,p2,p193,p919,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2750126148300103 : Nat.Prime 2750126148300103 :=
  certify 3 [2, 3, 11, 13, 13, 167, 2081, 709469] ⟨p2,p3,p11,p13,p13,p167,p2081,p709469,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p363016651575613597 : Nat.Prime 363016651575613597 :=
  certify 2 [2, 2, 3, 11, 2750126148300103] ⟨p2,p2,p3,p11,p2750126148300103,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p97571 : Nat.Prime 97571 :=
  certify 2 [2, 5, 11, 887] ⟨p2,p5,p11,p887,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p232999549 : Nat.Prime 232999549 :=
  certify 2 [2, 2, 3, 199, 97571] ⟨p2,p2,p3,p199,p97571,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p47013478293113412716589221299617791 : Nat.Prime 47013478293113412716589221299617791 :=
  certify 7 [2, 5, 17, 37, 97, 911, 232999549, 363016651575613597] ⟨p2,p5,p17,p37,p97,p911,p232999549,p363016651575613597,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p47013478293113412716589221299617793 : Nat.Prime 47013478293113412716589221299617793 :=
  certify 17 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3517] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3517,trivial⟩

theorem covered40 : Covered 40 := extend covered39 p3517 p47013478293113412716589221299617791 p47013478293113412716589221299617793

theorem p6983 : Nat.Prime 6983 := by norm_num

theorem p907 : Nat.Prime 907 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p32653 : Nat.Prime 32653 :=
  certify 2 [2, 2, 3, 3, 907] ⟨p2,p2,p3,p3,p907,trivial⟩

theorem p2213 : Nat.Prime 2213 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3740903 : Nat.Prime 3740903 :=
  certify 5 [2, 11, 97, 1753] ⟨p2,p11,p97,p1753,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p172001 : Nat.Prime 172001 :=
  certify 3 [2, 2, 2, 2, 2, 5, 5, 5, 43] ⟨p2,p2,p2,p2,p2,p5,p5,p5,p43,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1376009 : Nat.Prime 1376009 :=
  certify 3 [2, 2, 2, 172001] ⟨p2,p2,p2,p172001,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p11008073 : Nat.Prime 11008073 :=
  certify 3 [2, 2, 2, 1376009] ⟨p2,p2,p2,p1376009,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p16950484112762238943 : Nat.Prime 16950484112762238943 :=
  certify 3 [2, 3, 31, 2213, 3740903, 11008073] ⟨p2,p3,p31,p2213,p3740903,p11008073,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p203405809353146867317 : Nat.Prime 203405809353146867317 :=
  certify 2 [2, 2, 3, 16950484112762238943] ⟨p2,p2,p3,p16950484112762238943,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1220434856118881203903 : Nat.Prime 1220434856118881203903 :=
  certify 3 [2, 3, 203405809353146867317] ⟨p2,p3,p203405809353146867317,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p30610640597777058344035933917671 : Nat.Prime 30610640597777058344035933917671 :=
  certify 7 [2, 5, 11, 6983, 32653, 1220434856118881203903] ⟨p2,p5,p11,p6983,p32653,p1220434856118881203903,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p221927144333883672994260520903114751 : Nat.Prime 221927144333883672994260520903114751 :=
  certify 7 [2, 5, 5, 5, 29, 30610640597777058344035933917671] ⟨p2,p5,p5,p5,p29,p30610640597777058344035933917671,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p221927144333883672994260520903114753 : Nat.Prime 221927144333883672994260520903114753 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2767] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p2767,trivial⟩

theorem covered41 : Covered 41 := extend covered40 p2767 p221927144333883672994260520903114751 p221927144333883672994260520903114753

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p53527 : Nat.Prime 53527 :=
  certify 3 [2, 3, 11, 811] ⟨p2,p3,p11,p811,trivial⟩

theorem p293 : Nat.Prime 293 := by norm_num

theorem p11083 : Nat.Prime 11083 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p66810341107 : Nat.Prime 66810341107 :=
  certify 3 [2, 3, 3, 3, 3, 127, 293, 11083] ⟨p2,p3,p3,p3,p3,p127,p293,p11083,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p95271546418583 : Nat.Prime 95271546418583 :=
  certify 5 [2, 23, 31, 66810341107] ⟨p2,p23,p31,p66810341107,trivial⟩

theorem p461 : Nat.Prime 461 := by norm_num

theorem p1579 : Nat.Prime 1579 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p34739 : Nat.Prime 34739 :=
  certify 6 [2, 11, 1579] ⟨p2,p11,p1579,trivial⟩

theorem p8273 : Nat.Prime 8273 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p16547 : Nat.Prime 16547 :=
  certify 2 [2, 8273] ⟨p2,p8273,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p3474871 : Nat.Prime 3474871 :=
  certify 6 [2, 3, 5, 7, 16547] ⟨p2,p3,p5,p7,p16547,trivial⟩

theorem p347 : Nat.Prime 347 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2575878768650478792417155670917460787 : Nat.Prime 2575878768650478792417155670917460787 :=
  certify 3 [2, 3, 7, 17, 37, 53, 347, 461, 34739, 3474871, 95271546418583] ⟨p2,p3,p7,p17,p37,p53,p347,p461,p34739,p3474871,p95271546418583,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p25758787686504787924171556709174607871 : Nat.Prime 25758787686504787924171556709174607871 :=
  certify 7 [2, 5, 2575878768650478792417155670917460787] ⟨p2,p5,p2575878768650478792417155670917460787,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p25758787686504787924171556709174607873 : Nat.Prime 25758787686504787924171556709174607873 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53527] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p53527,trivial⟩

theorem covered42 : Covered 42 := extend covered41 p53527 p25758787686504787924171556709174607871 p25758787686504787924171556709174607873

theorem p8563 : Nat.Prime 8563 := by norm_num

theorem p1871 : Nat.Prime 1871 := by norm_num

theorem p419 : Nat.Prime 419 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p15923 : Nat.Prime 15923 :=
  certify 2 [2, 19, 419] ⟨p2,p19,p419,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p31847 : Nat.Prime 31847 :=
  certify 5 [2, 15923] ⟨p2,p15923,trivial⟩

theorem p733 : Nat.Prime 733 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5202924198583 : Nat.Prime 5202924198583 :=
  certify 3 [2, 3, 11, 11, 307, 733, 31847] ⟨p2,p3,p11,p11,p307,p733,p31847,trivial⟩

theorem p11497 : Nat.Prime 11497 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p388023751 : Nat.Prime 388023751 :=
  certify 11 [2, 3, 3, 3, 5, 5, 5, 5, 11497] ⟨p2,p3,p3,p3,p5,p5,p5,p5,p11497,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p436073363359814421683929 : Nat.Prime 436073363359814421683929 :=
  certify 13 [2, 2, 2, 3, 3, 3, 388023751, 5202924198583] ⟨p2,p2,p2,p3,p3,p3,p388023751,p5202924198583,trivial⟩

theorem p4603 : Nat.Prime 4603 := by norm_num

theorem p6367 : Nat.Prime 6367 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p24724624839001681281747272229042782207 : Nat.Prime 24724624839001681281747272229042782207 :=
  certify 5 [2, 11, 47, 1871, 4603, 6367, 436073363359814421683929] ⟨p2,p11,p47,p1871,p4603,p6367,p436073363359814421683929,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p24724624839001681281747272229042782209 : Nat.Prime 24724624839001681281747272229042782209 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 8563] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p8563,trivial⟩

theorem covered43 : Covered 43 := extend covered42 p8563 p24724624839001681281747272229042782207 p24724624839001681281747272229042782209

theorem p3733 : Nat.Prime 3733 := by norm_num

theorem p10501 : Nat.Prime 10501 := by norm_num

theorem p1051 : Nat.Prime 1051 := by norm_num

theorem p853 : Nat.Prime 853 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p39239 : Nat.Prime 39239 :=
  certify 7 [2, 23, 853] ⟨p2,p23,p853,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p78479 : Nat.Prime 78479 :=
  certify 7 [2, 39239] ⟨p2,p39239,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p69375437 : Nat.Prime 69375437 :=
  certify 2 [2, 2, 13, 17, 78479] ⟨p2,p2,p13,p17,p78479,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p274449228773 : Nat.Prime 274449228773 :=
  certify 2 [2, 2, 23, 43, 69375437] ⟨p2,p2,p23,p43,p69375437,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p131735629811041 : Nat.Prime 131735629811041 :=
  certify 23 [2, 2, 2, 2, 2, 3, 5, 274449228773] ⟨p2,p2,p2,p2,p2,p3,p5,p274449228773,trivial⟩

theorem p3119 : Nat.Prime 3119 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p13148269740180380129 : Nat.Prime 13148269740180380129 :=
  certify 3 [2, 2, 2, 2, 2, 3119, 131735629811041] ⟨p2,p2,p2,p2,p2,p3119,p131735629811041,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p110550651975436636124633 : Nat.Prime 110550651975436636124633 :=
  certify 3 [2, 2, 2, 1051, 13148269740180380129] ⟨p2,p2,p2,p1051,p13148269740180380129,trivial⟩

theorem p337 : Nat.Prime 337 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p15168977765453429117638377858361 : Nat.Prime 15168977765453429117638377858361 :=
  certify 43 [2, 2, 2, 3, 3, 3, 5, 13, 29, 337, 110550651975436636124633] ⟨p2,p2,p2,p3,p3,p3,p5,p13,p29,p337,p110550651975436636124633,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p64671510819100742420714165991603437567 : Nat.Prime 64671510819100742420714165991603437567 :=
  certify 5 [2, 7, 29, 10501, 15168977765453429117638377858361] ⟨p2,p7,p29,p10501,p15168977765453429117638377858361,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p64671510819100742420714165991603437569 : Nat.Prime 64671510819100742420714165991603437569 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3733] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3733,trivial⟩

theorem covered44 : Covered 44 := extend covered43 p3733 p64671510819100742420714165991603437567 p64671510819100742420714165991603437569

theorem p367 : Nat.Prime 367 := by norm_num

theorem p2161 : Nat.Prime 2161 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p25933 : Nat.Prime 25933 :=
  certify 2 [2, 2, 3, 2161] ⟨p2,p2,p3,p2161,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p54413 : Nat.Prime 54413 :=
  certify 2 [2, 2, 61, 223] ⟨p2,p2,p61,p223,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p108827 : Nat.Prime 108827 :=
  certify 2 [2, 54413] ⟨p2,p54413,trivial⟩

theorem p179 : Nat.Prime 179 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p77920133 : Nat.Prime 77920133 :=
  certify 2 [2, 2, 179, 108827] ⟨p2,p2,p179,p108827,trivial⟩

theorem p509 : Nat.Prime 509 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p207673 : Nat.Prime 207673 :=
  certify 5 [2, 2, 2, 3, 17, 509] ⟨p2,p2,p2,p3,p17,p509,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5599393185473968253 : Nat.Prime 5599393185473968253 :=
  certify 2 [2, 2, 19, 29, 157, 207673, 77920133] ⟨p2,p2,p19,p29,p157,p207673,p77920133,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p6537450276848348679491913186649 : Nat.Prime 6537450276848348679491913186649 :=
  certify 7 [2, 2, 2, 3, 3, 41, 101, 151, 25933, 5599393185473968253] ⟨p2,p2,p2,p3,p3,p41,p101,p151,p25933,p5599393185473968253,trivial⟩

theorem p7481 : Nat.Prime 7481 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p44887 : Nat.Prime 44887 :=
  certify 5 [2, 3, 7481] ⟨p2,p3,p7481,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p38148048974995937532925955937184776191 : Nat.Prime 38148048974995937532925955937184776191 :=
  certify 19 [2, 5, 13, 44887, 6537450276848348679491913186649] ⟨p2,p5,p13,p44887,p6537450276848348679491913186649,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p38148048974995937532925955937184776193 : Nat.Prime 38148048974995937532925955937184776193 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 367] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p367,trivial⟩

theorem covered45 : Covered 45 := extend covered44 p367 p38148048974995937532925955937184776191 p38148048974995937532925955937184776193

theorem p6737 : Nat.Prime 6737 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p53897 : Nat.Prime 53897 :=
  certify 3 [2, 2, 2, 6737] ⟨p2,p2,p2,p6737,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1424947 : Nat.Prime 1424947 :=
  certify 2 [2, 3, 31, 47, 163] ⟨p2,p3,p31,p47,p163,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p8549683 : Nat.Prime 8549683 :=
  certify 2 [2, 3, 1424947] ⟨p2,p3,p1424947,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p872067667 : Nat.Prime 872067667 :=
  certify 2 [2, 3, 17, 8549683] ⟨p2,p3,p17,p8549683,trivial⟩

theorem p10091 : Nat.Prime 10091 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1982397133 : Nat.Prime 1982397133 :=
  certify 7 [2, 2, 3, 3, 3, 17, 107, 10091] ⟨p2,p2,p3,p3,p3,p17,p107,p10091,trivial⟩

theorem p7039 : Nat.Prime 7039 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p28522166948818229 : Nat.Prime 28522166948818229 :=
  certify 2 [2, 2, 7, 73, 7039, 1982397133] ⟨p2,p2,p7,p73,p7039,p1982397133,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p49628570490943718460001 : Nat.Prime 49628570490943718460001 :=
  certify 19 [2, 2, 2, 2, 2, 3, 5, 5, 5, 5, 29, 28522166948818229] ⟨p2,p2,p2,p2,p2,p3,p5,p5,p5,p5,p29,p28522166948818229,trivial⟩

theorem p1531 : Nat.Prime 1531 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4087771 : Nat.Prime 4087771 :=
  certify 7 [2, 3, 5, 89, 1531] ⟨p2,p3,p5,p89,p1531,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p33614148157035793654693900498307049848831 : Nat.Prime 33614148157035793654693900498307049848831 :=
  certify 13 [2, 5, 19, 4087771, 872067667, 49628570490943718460001] ⟨p2,p5,p19,p4087771,p872067667,p49628570490943718460001,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p33614148157035793654693900498307049848833 : Nat.Prime 33614148157035793654693900498307049848833 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53897] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p53897,trivial⟩

theorem covered46 : Covered 46 := extend covered45 p53897 p33614148157035793654693900498307049848831 p33614148157035793654693900498307049848833

theorem p991 : Nat.Prime 991 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45587 : Nat.Prime 45587 :=
  certify 2 [2, 23, 991] ⟨p2,p23,p991,trivial⟩

theorem p2689 : Nat.Prime 2689 := by norm_num

theorem p9803 : Nat.Prime 9803 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4058443 : Nat.Prime 4058443 :=
  certify 2 [2, 3, 3, 23, 9803] ⟨p2,p3,p3,p23,p9803,trivial⟩

theorem p131 : Nat.Prime 131 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p30554201 : Nat.Prime 30554201 :=
  certify 6 [2, 2, 2, 5, 5, 227, 673] ⟨p2,p2,p2,p5,p5,p227,p673,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4277588141 : Nat.Prime 4277588141 :=
  certify 3 [2, 2, 5, 7, 30554201] ⟨p2,p2,p5,p7,p30554201,trivial⟩

theorem p6959 : Nat.Prime 6959 := by norm_num

theorem p8297 : Nat.Prime 8297 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p66377 : Nat.Prime 66377 :=
  certify 3 [2, 2, 2, 8297] ⟨p2,p2,p2,p8297,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p48720719 : Nat.Prime 48720719 :=
  certify 11 [2, 367, 66377] ⟨p2,p367,p66377,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p97441439 : Nat.Prime 97441439 :=
  certify 7 [2, 48720719] ⟨p2,p48720719,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p67636447747066926342483839 : Nat.Prime 67636447747066926342483839 :=
  certify 11 [2, 89, 131, 6959, 97441439, 4277588141] ⟨p2,p89,p131,p6959,p97441439,p4277588141,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p170588512017528700150642615583389444472831 : Nat.Prime 170588512017528700150642615583389444472831 :=
  certify 11 [2, 5, 11, 11, 191, 2689, 4058443, 67636447747066926342483839] ⟨p2,p5,p11,p11,p191,p2689,p4058443,p67636447747066926342483839,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p170588512017528700150642615583389444472833 : Nat.Prime 170588512017528700150642615583389444472833 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 45587] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p45587,trivial⟩

theorem covered47 : Covered 47 := extend covered46 p45587 p170588512017528700150642615583389444472831 p170588512017528700150642615583389444472833

theorem p5087 : Nat.Prime 5087 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p89669 : Nat.Prime 89669 :=
  certify 2 [2, 2, 29, 773] ⟨p2,p2,p29,p773,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45193177 : Nat.Prime 45193177 :=
  certify 5 [2, 2, 2, 3, 3, 7, 89669] ⟨p2,p2,p2,p3,p3,p7,p89669,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p723090833 : Nat.Prime 723090833 :=
  certify 3 [2, 2, 2, 2, 45193177] ⟨p2,p2,p2,p2,p45193177,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p617473 : Nat.Prime 617473 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 67] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p67,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p92620951 : Nat.Prime 92620951 :=
  certify 3 [2, 3, 5, 5, 617473] ⟨p2,p3,p5,p5,p617473,trivial⟩

theorem p2089 : Nat.Prime 2089 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p83561 : Nat.Prime 83561 :=
  certify 3 [2, 2, 2, 5, 2089] ⟨p2,p2,p2,p5,p2089,trivial⟩

theorem p4157 : Nat.Prime 4157 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p86781533 : Nat.Prime 86781533 :=
  certify 2 [2, 2, 17, 307, 4157] ⟨p2,p2,p17,p307,p4157,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p262080229661 : Nat.Prime 262080229661 :=
  certify 2 [2, 2, 5, 151, 86781533] ⟨p2,p2,p5,p151,p86781533,trivial⟩

theorem p2269 : Nat.Prime 2269 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p46383483205863103 : Nat.Prime 46383483205863103 :=
  certify 3 [2, 3, 13, 2269, 262080229661] ⟨p2,p3,p13,p2269,p262080229661,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p170537410567265576990453 : Nat.Prime 170537410567265576990453 :=
  certify 2 [2, 2, 11, 83561, 46383483205863103] ⟨p2,p2,p11,p83561,p46383483205863103,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p114214634957312632680323642986733336788991 : Nat.Prime 114214634957312632680323642986733336788991 :=
  certify 7 [2, 5, 92620951, 723090833, 170537410567265576990453] ⟨p2,p5,p92620951,p723090833,p170537410567265576990453,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p114214634957312632680323642986733336788993 : Nat.Prime 114214634957312632680323642986733336788993 :=
  certify 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 5087] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p5087,trivial⟩

theorem covered48 : Covered 48 := extend covered47 p5087 p114214634957312632680323642986733336788991 p114214634957312632680323642986733336788993

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p132757 : Nat.Prime 132757 :=
  certify 6 [2, 2, 3, 13, 23, 37] ⟨p2,p2,p3,p13,p23,p37,trivial⟩

theorem p353 : Nat.Prime 353 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p515381 : Nat.Prime 515381 :=
  certify 2 [2, 2, 5, 73, 353] ⟨p2,p2,p5,p73,p353,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1030763 : Nat.Prime 1030763 :=
  certify 2 [2, 515381] ⟨p2,p515381,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p87221 : Nat.Prime 87221 :=
  certify 10 [2, 2, 5, 7, 7, 89] ⟨p2,p2,p5,p7,p7,p89,trivial⟩

theorem p5591 : Nat.Prime 5591 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p42614603 : Nat.Prime 42614603 :=
  certify 2 [2, 37, 103, 5591] ⟨p2,p37,p103,p5591,trivial⟩

theorem p1709 : Nat.Prime 1709 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5680611809107 : Nat.Prime 5680611809107 :=
  certify 3 [2, 3, 13, 1709, 42614603] ⟨p2,p3,p13,p1709,p42614603,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p159057130654997 : Nat.Prime 159057130654997 :=
  certify 2 [2, 2, 7, 5680611809107] ⟨p2,p2,p7,p5680611809107,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p85799405068354979583156787 : Nat.Prime 85799405068354979583156787 :=
  certify 2 [2, 3, 87221, 1030763, 159057130654997] ⟨p2,p3,p87221,p1030763,p159057130654997,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p5041916239436812020224625431269 : Nat.Prime 5041916239436812020224625431269 :=
  certify 6 [2, 2, 3, 59, 83, 85799405068354979583156787] ⟨p2,p2,p3,p59,p83,p85799405068354979583156787,trivial⟩

theorem p709 : Nat.Prime 709 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p73090811 : Nat.Prime 73090811 :=
  certify 6 [2, 5, 13, 13, 61, 709] ⟨p2,p5,p13,p13,p61,p709,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p17884166258731613733133547322968064783286271 : Nat.Prime 17884166258731613733133547322968064783286271 :=
  certify 7 [2, 5, 23, 211, 73090811, 5041916239436812020224625431269] ⟨p2,p5,p23,p211,p73090811,p5041916239436812020224625431269,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p17884166258731613733133547322968064783286273 : Nat.Prime 17884166258731613733133547322968064783286273 :=
  certify 5 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 132757] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p132757,trivial⟩

theorem covered49 : Covered 49 := extend covered48 p132757 p17884166258731613733133547322968064783286271 p17884166258731613733133547322968064783286273

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p14753 : Nat.Prime 14753 :=
  certify 3 [2, 2, 2, 2, 2, 461] ⟨p2,p2,p2,p2,p2,p461,trivial⟩

theorem p4297 : Nat.Prime 4297 := by norm_num

theorem p571 : Nat.Prime 571 := by norm_num

theorem p4793 : Nat.Prime 4793 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p16420819 : Nat.Prime 16420819 :=
  certify 2 [2, 3, 571, 4793] ⟨p2,p3,p571,p4793,trivial⟩

theorem p499 : Nat.Prime 499 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p2137717 : Nat.Prime 2137717 :=
  certify 2 [2, 2, 3, 3, 7, 17, 499] ⟨p2,p2,p3,p3,p7,p17,p499,trivial⟩

theorem p1823 : Nat.Prime 1823 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p43753 : Nat.Prime 43753 :=
  certify 7 [2, 2, 2, 3, 1823] ⟨p2,p2,p2,p3,p1823,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p262519 : Nat.Prime 262519 :=
  certify 6 [2, 3, 43753] ⟨p2,p3,p43753,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p4681277098540852173125579 : Nat.Prime 4681277098540852173125579 :=
  certify 2 [2, 17, 67, 223, 262519, 2137717, 16420819] ⟨p2,p17,p67,p223,p262519,p2137717,p16420819,trivial⟩

theorem p547 : Nat.Prime 547 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p45949 : Nat.Prime 45949 :=
  certify 2 [2, 2, 3, 7, 547] ⟨p2,p2,p3,p7,p547,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p1595181610388730419985856653756937 : Nat.Prime 1595181610388730419985856653756937 :=
  certify 7 [2, 2, 2, 3, 3, 103, 45949, 4681277098540852173125579] ⟨p2,p2,p2,p3,p3,p103,p45949,p4681277098540852173125579,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p27417981519361498458716904164774233157 : Nat.Prime 27417981519361498458716904164774233157 :=
  certify 2 [2, 2, 4297, 1595181610388730419985856653756937] ⟨p2,p2,p4297,p1595181610388730419985856653756937,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p11924573686437664186668238525535279936176127 : Nat.Prime 11924573686437664186668238525535279936176127 :=
  certify 5 [2, 11, 53, 373, 27417981519361498458716904164774233157] ⟨p2,p11,p53,p373,p27417981519361498458716904164774233157,trivial⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem p11924573686437664186668238525535279936176129 : Nat.Prime 11924573686437664186668238525535279936176129 :=
  certify 13 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14753] ⟨p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p2,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p3,p14753,trivial⟩

theorem covered50 : Covered 50 := extend covered49 p14753 p11924573686437664186668238525535279936176127 p11924573686437664186668238525535279936176129

end SixPowers

theorem OMA.solution : OMA.R_oeis_a225057_R1.H1 := SixPowers.covered50
