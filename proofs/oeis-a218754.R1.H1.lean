import OMAReductions.R_oeis_a218754_R1

namespace A218754Finite
open OMA.S_oeis_a218754

private def commonMultiple : ℕ := 6933227446709815985100365752656802704873810800322885160422923611994291696838396754421041365260072048488179824232557490401323963601716735611135575071170857553760618809075569519109335980347688947498256319991476010711398311235617347916866425209267977838499172819922651413603062104100362398671852657538221846892709911028445456840880968413852711309442269530040051483091610852259205902655174638434693630238946637582468200943022173354438023490835444363461815047477810032740507123405098181695230856613605878946446273170294880834078514104927676185739215130797456155997703546374920824994970849440426415050964100835136282762135318802976465567240129752810465525635483568664546238329175292084661645825126471124340218692050737292711918101502251946735997699951211025136269381729133094941227950632077257293590681999238611482216038674544258198093560764074877124456180887510752740901219474893141221223612285064889663920151719576401678230925039014949059315820501261603947239988722755399626661410902126841626327270785510333897112490368587576036671069827407405097345476730609306421761713217707244663269098624610833686494980041400939642076101578244663165398889210854063394072250242842711625402778276466731256720168686793379333333628432487395640094262310338502944141268945076843640927407904233650577113732575909023787043384680308465975587101028633849725969749947849750302339372800000

private def covers (start : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (commonMultiple % (start+j+1) = 0) && covers start j

private theorem divides_of_covers {start len : ℕ} (h : covers start len = true)
    {q : ℕ} (lo : start < q) (hi : q ≤ start+len) : q ∣ commonMultiple := by
  induction len with
  | zero => omega
  | succ len ih =>
    simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases e : q = start+len+1
    · exact e ▸ Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 8192 in
private theorem complete {q : ℕ} (lo : 0<q) (hi : q≤3156) : q ∣ commonMultiple :=
  divides_of_covers (start:=0) (len:=3156) (by decide +kernel) lo hi

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p.sqrt ≤ 3156 ∧ p.gcd commonMultiple = 1)

private theorem primeTest_sound {p : ℕ} (h : primeTest p = true) : p.Prime := by
  simp only [primeTest,decide_eq_true_eq] at h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h.1,?_⟩
  intro q hq hroot hdvd
  have hg := Nat.dvd_gcd hdvd (complete (by omega) (hroot.trans h.2.1))
  rw [h.2.2, Nat.dvd_one] at hg
  omega


private def smallPrime (p : ℕ) : Bool :=
  if p ≤ 60 then decide p.Prime
  else decide (2 ≤ p ∧ p.sqrt ≤ 60 ∧ p.gcd (Nat.factorial 60) = 1)

private theorem smallPrime_sound {p : ℕ} (h : smallPrime p = true) : p.Prime := by
  unfold smallPrime at h
  split at h
  · exact of_decide_eq_true h
  · have h' := of_decide_eq_true h
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨h'.1,?_⟩
    intro q hq hroot hdvd
    have hg := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0<q) (hroot.trans h'.2.1))
    rw [h'.2.2,Nat.dvd_one] at hg
    omega

private def Conclusion (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+c n*q ∧ 2*q ≤ n ∧ (p^2+3*p*q+q^2).Prime

private def test (n q : ℕ) : Bool :=
  let p := n-c n*q
  (((smallPrime p && smallPrime q) && decide (n=p+c n*q ∧ 2*q≤n)) && primeTest (p^2+3*p*q+q^2))

private theorem witness {n q : ℕ} (h : test n q = true) : Conclusion n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨_,q,smallPrime_sound h.1.1.1,smallPrime_sound h.1.1.2,h.1.2.1,h.1.2.2,primeTest_sound h.2⟩

private def certificate (n : ℕ) : List ℕ → Bool
  | [] => true
  | w::ws => test n w && certificate (n+1) ws

private theorem sound (ws : List ℕ) (n : ℕ) (h : certificate n ws = true)
    {x : ℕ} (lo : n≤x) (hi : x<n+ws.length) : Conclusion x := by
  induction ws generalizing n with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [certificate,Bool.and_eq_true] at h
    by_cases e : x=n
    · subst x; exact witness h.1
    · apply ih (n+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

set_option maxRecDepth 8192 in
private theorem block0 {x : ℕ} (lo : 1188≤x) (hi : x<1220) :
    Conclusion x := sound [7,151,61,19,29,137,41,7,67,17,137,269,13,181,349,97,11,2,19,73,37,89,23,251,89,13,13,11,269,83,5,199] 1188 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block1 {x : ℕ} (lo : 1220≤x) (hi : x<1252) :
    Conclusion x := sound [67,29,5,5,53,19,109,5,5,29,37,439,19,2,3,17,19,3,331,11,23,89,13,97,13,37,29,47,47,79,13,19] 1220 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block2 {x : ℕ} (lo : 1252≤x) (hi : x<1284) :
    Conclusion x := sound [23,2,31,13,139,13,107,251,29,271,223,2,71,71,17,37,31,19,11,71,43,193,211,23,179,53,47,151,3,11,3,3] 1252 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block3 {x : ℕ} (lo : 1284≤x) (hi : x<1316) :
    Conclusion x := sound [5,3,277,2,71,5,7,31,3,2,5,3,5,7,7,5,3,5,13,3,73,7,5,47,5,109,7,5,149,5,101,13] 1284 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block4 {x : ℕ} (lo : 1316≤x) (hi : x<1348) :
    Conclusion x := sound [19,7,41,101,71,79,109,13,3,17,5,3,157,179,11,5,13,7,163,19,149,137,11,61,13,11,113,107,43,13,19,157] 1316 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block5 {x : ℕ} (lo : 1348≤x) (hi : x<1380) :
    Conclusion x := sound [197,11,73,79,313,13,53,29,37,103,61,19,59,239,59,67,271,19,59,83,7,139,241,41,5,293,151,7,127,2,71,41] 1348 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block6 {x : ℕ} (lo : 1380≤x) (hi : x<1412) :
    Conclusion x := sound [19,331,103,43,191,2,5,43,61,211,101,5,19,37,103,79,107,53,31,19,109,241,3,233,31,3,7,53,47,389,43,19] 1380 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block7 {x : ℕ} (lo : 1412≤x) (hi : x<1444) :
    Conclusion x := sound [673,7,5,47,7,193,97,5,101,59,163,7,211,59,107,197,5,31,7,101,659,5,53,31,139,2,71,419,41,61,3,97] 1412 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block8 {x : ℕ} (lo : 1444≤x) (hi : x<1476) :
    Conclusion x := sound [11,3,19,127,157,61,131,101,5,43,73,11,17,5,5,139,13,31,233,5,163,7,37,137,41,11,11,229,19,13,41,131] 1444 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block9 {x : ℕ} (lo : 1476≤x) (hi : x<1508) :
    Conclusion x := sound [29,127,157,181,41,11,193,97,13,29,467,53,37,499,43,19,3,47,11,3,7,2,17,59,7,241,3,2,23,3,67,7] 1476 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block10 {x : ℕ} (lo : 1508≤x) (hi : x<1540) :
    Conclusion x := sound [61,41,17,41,23,13,3,17,29,3,67,19,37,19,83,47,31,37,607,17,5,41,47,151,73,5,3,23,47,3,7,79] 1508 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block11 {x : ℕ} (lo : 1540≤x) (hi : x<1572) :
    Conclusion x := sound [17,71,103,157,223,7,239,2,167,331,19,151,263,467,5,31,157,17,47,5,7,199,19,2,113,71,7,7,97,19,11,59] 1540 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block12 {x : ℕ} (lo : 1572≤x) (hi : x<1604) :
    Conclusion x := sound [5,7,43,2,17,5,107,409,13,11,29,2,31,67,307,107,101,131,7,271,13,13,11,71,17,7,127,109,17,149,19,163] 1572 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block13 {x : ℕ} (lo : 1604≤x) (hi : x<1636) :
    Conclusion x := sound [151,2,167,197,7,79,79,29,3,17,5,3,19,5,17,5,7,19,193,2,3,251,7,3,7,59,3,41,13,3,331,7] 1604 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block14 {x : ℕ} (lo : 1636≤x) (hi : x<1668) :
    Conclusion x := sound [17,167,67,139,3,29,5,3,43,13,157,5,137,89,41,79,103,17,83,23,19,103,277,139,41,101,43,277,181,97,239,2] 1636 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block15 {x : ℕ} (lo : 1668≤x) (hi : x<1700) :
    Conclusion x := sound [11,151,7,31,53,197,53,19,19,7,41,11,11,199,19,227,113,53,17,43,571,59,131,11,29,13,31,19,389,2,31,199] 1668 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block16 {x : ℕ} (lo : 1700≤x) (hi : x<1732) :
    Conclusion x := sound [3,19,3,2,181,3,79,137,41,71,17,211,3,53,5,3,17,97,271,5,113,29,23,463,421,2,59,17,7,31,7,139] 1700 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block17 {x : ℕ} (lo : 1732≤x) (hi : x<1764) :
    Conclusion x := sound [23,17,11,7,37,2,5,569,47,211,73,5,23,2,79,73,127,41,17,71,19,43,61,23,257,113,11,331,13,131,3,167] 1732 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block18 {x : ℕ} (lo : 1764≤x) (hi : x<1796) :
    Conclusion x := sound [11,3,67,17,47,11,11,19,73,13,173,11,17,103,151,19,71,11,5,613,43,59,179,5,5,211,7,61,83,5,11,37] 1764 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block19 {x : ℕ} (lo : 1796≤x) (hi : x<1828) :
    Conclusion x := sound [19,7,101,431,11,139,13,13,191,11,17,433,61,179,23,11,23,97,13,13,5,137,41,229,79,5,383,17,13,79,37,2] 1796 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block20 {x : ℕ} (lo : 1828≤x) (hi : x<1860) :
    Conclusion x := sound [17,41,7,619,109,23,101,23,59,7,7,101,131,59,233,103,181,7,59,197,17,211,103,71,443,53,23,277,199,67,137,29] 1828 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block21 {x : ℕ} (lo : 1860≤x) (hi : x<1892) :
    Conclusion x := sound [13,139,163,37,281,17,5,283,211,61,149,5,83,13,211,67,29,23,5,79,13,79,383,2,151,31,127,263,317,11,19,79] 1860 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block22 {x : ℕ} (lo : 1892≤x) (hi : x<1924) :
    Conclusion x := sound [3,13,23,3,7,43,31,19,11,101,233,7,31,2,5,53,37,19,3,5,5,3,41,97,37,5,11,71,19,211,199,23] 1892 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block23 {x : ℕ} (lo : 1924≤x) (hi : x<1956) :
    Conclusion x := sound [11,71,179,103,151,11,107,71,19,73,181,11,59,137,7,19,7,109,53,83,73,7,67,7,47,41,17,19,283,2,53,41] 1924 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block24 {x : ℕ} (lo : 1956≤x) (hi : x<1988) :
    Conclusion x := sound [5,67,7,379,59,5,29,7,163,7,179,17,61,31,109,131,359,107,61,211,349,73,5,89,29,211,3,2,11,3,199,37] 1956 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block25 {x : ℕ} (lo : 1988≤x) (hi : x<2020) :
    Conclusion x := sound [127,89,11,29,5,73,163,11,17,5,47,139,7,11,3,2,11,3,229,5,11,29,11,31,19,17,83,11,109,73,67,11] 1988 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block26 {x : ℕ} (lo : 2020≤x) (hi : x<2052) :
    Conclusion x := sound [41,11,5,73,73,163,317,5,11,61,157,19,5,167,41,61,409,5,41,11,13,109,3,193,173,3,17,163,31,151,53,89] 2020 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block27 {x : ℕ} (lo : 2052≤x) (hi : x<2084) :
    Conclusion x := sound [23,13,103,97,59,53,47,31,43,29,83,17,113,19,37,157,191,251,31,61,3,113,71,3,7,127,127,31,17,101,43,7] 2052 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block28 {x : ℕ} (lo : 2084≤x) (hi : x<2116) :
    Conclusion x := sound [3,67,59,3,5,211,3,19,3,3,271,3,7,17,11,431,11,31,13,7,5,47,89,103,487,5,11,11,43,13,3,13] 2084 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block29 {x : ℕ} (lo : 2116≤x) (hi : x<2148) :
    Conclusion x := sound [167,3,241,19,7,11,83,173,11,43,37,7,17,191,31,109,139,73,5,2,37,67,151,5,71,281,103,97,13,2,17,2] 2116 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block30 {x : ℕ} (lo : 2148≤x) (hi : x<2180) :
    Conclusion x := sound [7,241,13,41,53,83,11,7,367,13,47,11,19,31,19,13,11,11,5,97,307,71,107,5,59,37,163,11,89,47,97,19] 2148 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block31 {x : ℕ} (lo : 2180≤x) (hi : x<2212) :
    Conclusion x := sound [307,19,3,83,5,3,607,23,101,5,11,31,103,47,41,89,107,97,37,229,71,11,59,37,61,47,179,47,127,211,31,71] 2180 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block32 {x : ℕ} (lo : 2212≤x) (hi : x<2244) :
    Conclusion x := sound [5,173,71,109,349,2,5,179,13,61,19,5,11,41,89,163,7,139,281,59,19,13,373,7,29,47,17,79,3,19,5,3] 2212 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block33 {x : ℕ} (lo : 2244≤x) (hi : x<2276) :
    Conclusion x := sound [23,103,499,2,251,149,11,19,13,233,191,17,5,97,7,19,149,5,19,157,43,7,29,23,17,79,3,29,3,3,61,3] 2244 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block34 {x : ℕ} (lo : 2276≤x) (hi : x<2308) :
    Conclusion x := sound [97,2,11,29,29,19,79,167,311,17,269,73,151,11,3,179,19,3,73,29,29,383,11,31,3,31,29,3,23,433,277,7] 2276 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block35 {x : ℕ} (lo : 2308≤x) (hi : x<2340) :
    Conclusion x := sound [11,11,41,19,3,167,41,3,229,103,331,11,23,41,29,43,31,29,17,23,41,61,19,29,59,167,131,61,199,47,41,101] 2308 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block36 {x : ℕ} (lo : 2340≤x) (hi : x<2372) :
    Conclusion x := sound [29,619,349,17,3,71,5,3,37,19,3,5,139,3,3,2,47,3,17,109,19,61,23,353,53,61,79,73,71,29,37,109] 2340 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block37 {x : ℕ} (lo : 2372≤x) (hi : x<2404) :
    Conclusion x := sound [103,43,263,2,19,67,67,19,47,71,5,37,3,23,149,3,7,409,7,59,59,2,11,7,7,7,47,11,29,151,13,7] 2372 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block38 {x : ℕ} (lo : 2404≤x) (hi : x<2436) :
    Conclusion x := sound [5,11,7,37,31,5,17,359,19,7,3,13,317,3,7,139,3,349,29,3,53,7,139,17,5,29,13,19,163,5,281,47] 2404 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block39 {x : ℕ} (lo : 2436≤x) (hi : x<2468) :
    Conclusion x := sound [149,43,97,29,41,29,19,13,61,2,149,53,7,19,3,29,59,3,43,7,457,73,587,11,13,19,79,2,41,131,109,67] 2436 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block40 {x : ℕ} (lo : 2468≤x) (hi : x<2500) :
    Conclusion x := sound [31,131,11,41,73,13,163,47,29,53,11,241,103,11,5,347,11,43,19,5,347,11,67,109,109,103,281,11,37,43,277,31] 2468 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block41 {x : ℕ} (lo : 2500≤x) (hi : x<2532) :
    Conclusion x := sound [53,59,373,43,421,19,107,2,61,31,37,59,53,83,41,61,79,193,251,41,17,241,283,227,3,2,5,3,241,271,107,5] 2500 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block42 {x : ℕ} (lo : 2532≤x) (hi : x<2564) :
    Conclusion x := sound [29,37,13,97,179,17,71,61,151,59,3,2,41,3,157,13,71,461,109,79,13,2,281,2,167,67,547,139,29,29,13,73] 2532 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block43 {x : ℕ} (lo : 2564≤x) (hi : x<2596) :
    Conclusion x := sound [181,13,149,137,127,61,13,241,419,113,31,13,37,223,101,149,41,19,3,2,41,3,7,577,31,29,59,101,13,7,43,79] 2564 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block44 {x : ℕ} (lo : 2596≤x) (hi : x<2628) :
    Conclusion x := sound [137,197,7,151,97,31,269,83,83,7,229,83,167,71,17,151,109,37,71,71,59,43,331,31,3,41,13,3,3,2,47,3] 2596 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block45 {x : ℕ} (lo : 2628≤x) (hi : x<2660) :
    Conclusion x := sound [97,19,73,79,53,47,13,13,79,43,191,149,47,109,853,83,23,53,67,13,211,59,41,29,5,277,523,31,197,5,241,109] 2628 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block46 {x : ℕ} (lo : 2660≤x) (hi : x<2692) :
    Conclusion x := sound [67,79,53,2,43,67,19,23,11,149,7,61,379,47,251,59,5,7,157,11,47,5,5,937,13,19,227,5,17,241,3,41] 2660 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block47 {x : ℕ} (lo : 2692≤x) (hi : x<2724) :
    Conclusion x := sound [149,3,101,43,79,2,5,269,13,19,163,5,173,17,17,37,157,19,11,311,19,13,193,2,17,2,31,181,31,11,23,17] 2692 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block48 {x : ℕ} (lo : 2724≤x) (hi : x<2756) :
    Conclusion x := sound [31,19,37,47,107,89,23,19,3,17,3,3,7,3,31,5,29,29,53,7,241,13,167,227,227,31,31,31,59,17,41,31] 2724 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block49 {x : ℕ} (lo : 2756≤x) (hi : x<2788) :
    Conclusion x := sound [109,23,5,191,11,151,43,5,11,113,47,37,151,29,29,11,5,397,523,11,89,5,47,61,13,31,5,47,71,271,37,5] 2756 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block50 {x : ℕ} (lo : 2788≤x) (hi : x<2820) :
    Conclusion x := sound [11,71,37,31,79,13,3,2,89,3,31,11,3,41,89,3,673,43,197,2,5,439,13,11,233,5,13,7,19,53,17,11] 2788 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block51 {x : ℕ} (lo : 2820≤x) (hi : x<2852) :
    Conclusion x := sound [17,379,3,13,5,3,97,13,97,5,53,41,83,127,43,17,107,17,41,31,3,89,23,3,11,67,127,47,5,29,7,79] 2820 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block52 {x : ℕ} (lo : 2852≤x) (hi : x<2884) :
    Conclusion x := sound [103,5,233,11,5,7,307,11,41,5,59,103,31,23,47,173,7,79,13,61,293,107,41,7,127,43,167,41,19,109,79,13] 2852 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block53 {x : ℕ} (lo : 2884≤x) (hi : x<2916) :
    Conclusion x := sound [773,47,29,97,241,19,47,89,59,103,211,31,17,53,41,19,211,41,23,233,71,103,139,2,431,131,67,61,79,17,5,29] 2884 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block54 {x : ℕ} (lo : 2916≤x) (hi : x<2948) :
    Conclusion x := sound [79,103,31,5,11,59,13,43,613,11,47,587,31,331,73,11,29,83,73,13,229,17,137,41,43,181,3,107,5,3,7,97] 2916 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block55 {x : ℕ} (lo : 2948≤x) (hi : x<2980) :
    Conclusion x := sound [31,5,23,59,13,7,271,103,47,1217,41,31,43,29,83,137,11,13,109,127,5,101,17,109,223,2,3,11,97,3,211,31] 2948 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block56 {x : ℕ} (lo : 2980≤x) (hi : x<3001) :
    Conclusion x := sound [41,131,29,43,31,151,17,17,131,139,19,79,29,53,31,79,79,293,71,41,83] 2980 (by decide +kernel) lo hi

theorem finite_bound : OMA.R_oeis_a218754_R1.H1 := by
  intro n hn hmax
  by_cases h2084 : n < 2084
  · by_cases h1636 : n < 1636
    · by_cases h1412 : n < 1412
      · by_cases h1284 : n < 1284
        · by_cases h1220 : n < 1220
          · exact block0 (by omega) (by omega)
          · by_cases h1252 : n < 1252
            · exact block1 (by omega) (by omega)
            · exact block2 (by omega) (by omega)
        · by_cases h1348 : n < 1348
          · by_cases h1316 : n < 1316
            · exact block3 (by omega) (by omega)
            · exact block4 (by omega) (by omega)
          · by_cases h1380 : n < 1380
            · exact block5 (by omega) (by omega)
            · exact block6 (by omega) (by omega)
      · by_cases h1508 : n < 1508
        · by_cases h1444 : n < 1444
          · exact block7 (by omega) (by omega)
          · by_cases h1476 : n < 1476
            · exact block8 (by omega) (by omega)
            · exact block9 (by omega) (by omega)
        · by_cases h1572 : n < 1572
          · by_cases h1540 : n < 1540
            · exact block10 (by omega) (by omega)
            · exact block11 (by omega) (by omega)
          · by_cases h1604 : n < 1604
            · exact block12 (by omega) (by omega)
            · exact block13 (by omega) (by omega)
    · by_cases h1860 : n < 1860
      · by_cases h1732 : n < 1732
        · by_cases h1668 : n < 1668
          · exact block14 (by omega) (by omega)
          · by_cases h1700 : n < 1700
            · exact block15 (by omega) (by omega)
            · exact block16 (by omega) (by omega)
        · by_cases h1796 : n < 1796
          · by_cases h1764 : n < 1764
            · exact block17 (by omega) (by omega)
            · exact block18 (by omega) (by omega)
          · by_cases h1828 : n < 1828
            · exact block19 (by omega) (by omega)
            · exact block20 (by omega) (by omega)
      · by_cases h1956 : n < 1956
        · by_cases h1892 : n < 1892
          · exact block21 (by omega) (by omega)
          · by_cases h1924 : n < 1924
            · exact block22 (by omega) (by omega)
            · exact block23 (by omega) (by omega)
        · by_cases h2020 : n < 2020
          · by_cases h1988 : n < 1988
            · exact block24 (by omega) (by omega)
            · exact block25 (by omega) (by omega)
          · by_cases h2052 : n < 2052
            · exact block26 (by omega) (by omega)
            · exact block27 (by omega) (by omega)
  · by_cases h2532 : n < 2532
    · by_cases h2308 : n < 2308
      · by_cases h2180 : n < 2180
        · by_cases h2116 : n < 2116
          · exact block28 (by omega) (by omega)
          · by_cases h2148 : n < 2148
            · exact block29 (by omega) (by omega)
            · exact block30 (by omega) (by omega)
        · by_cases h2244 : n < 2244
          · by_cases h2212 : n < 2212
            · exact block31 (by omega) (by omega)
            · exact block32 (by omega) (by omega)
          · by_cases h2276 : n < 2276
            · exact block33 (by omega) (by omega)
            · exact block34 (by omega) (by omega)
      · by_cases h2404 : n < 2404
        · by_cases h2340 : n < 2340
          · exact block35 (by omega) (by omega)
          · by_cases h2372 : n < 2372
            · exact block36 (by omega) (by omega)
            · exact block37 (by omega) (by omega)
        · by_cases h2468 : n < 2468
          · by_cases h2436 : n < 2436
            · exact block38 (by omega) (by omega)
            · exact block39 (by omega) (by omega)
          · by_cases h2500 : n < 2500
            · exact block40 (by omega) (by omega)
            · exact block41 (by omega) (by omega)
    · by_cases h2756 : n < 2756
      · by_cases h2628 : n < 2628
        · by_cases h2564 : n < 2564
          · exact block42 (by omega) (by omega)
          · by_cases h2596 : n < 2596
            · exact block43 (by omega) (by omega)
            · exact block44 (by omega) (by omega)
        · by_cases h2692 : n < 2692
          · by_cases h2660 : n < 2660
            · exact block45 (by omega) (by omega)
            · exact block46 (by omega) (by omega)
          · by_cases h2724 : n < 2724
            · exact block47 (by omega) (by omega)
            · exact block48 (by omega) (by omega)
      · by_cases h2884 : n < 2884
        · by_cases h2820 : n < 2820
          · by_cases h2788 : n < 2788
            · exact block49 (by omega) (by omega)
            · exact block50 (by omega) (by omega)
          · by_cases h2852 : n < 2852
            · exact block51 (by omega) (by omega)
            · exact block52 (by omega) (by omega)
        · by_cases h2948 : n < 2948
          · by_cases h2916 : n < 2916
            · exact block53 (by omega) (by omega)
            · exact block54 (by omega) (by omega)
          · by_cases h2980 : n < 2980
            · exact block55 (by omega) (by omega)
            · exact block56 (by omega) (by omega)
end A218754Finite

theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := A218754Finite.finite_bound
