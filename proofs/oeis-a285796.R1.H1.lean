import OMAReductions.R_oeis_a285796_R1

namespace A285796Finite

private def Conclusion (n : ℕ) : Prop :=
  ∃ a b : ℕ, 0<a ∧ 0<b ∧ a+b=n ∧ ArithmeticFunction.moebius a=1 ∧ ArithmeticFunction.moebius b=1

private def test (n a : ℕ) : Bool :=
  decide (0<a ∧ 0<n-a ∧ a+(n-a)=n ∧ ArithmeticFunction.moebius a=1 ∧ ArithmeticFunction.moebius (n-a)=1)

private theorem witness {n a : ℕ} (h : test n a = true) : Conclusion n := by
  exact ⟨a,n-a,of_decide_eq_true h⟩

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
private theorem block0 {x : ℕ} (lo : 83≤x) (hi : x<115) :
    Conclusion x := sound [1,10,34,1,1,1,15,21,6,1,6,1,1,1,6,21,6,6,6,15,10,10,10,15,1,14,14,15,26,1,22,21] 83 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block1 {x : ℕ} (lo : 115≤x) (hi : x<147) :
    Conclusion x := sound [21,1,6,33,1,1,6,35,1,1,6,15,21,6,6,1,38,10,10,1,1,14,14,15,6,6,22,1,1,1,22,1] 115 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block2 {x : ℕ} (lo : 147≤x) (hi : x<179) :
    Conclusion x := sound [1,6,6,21,6,6,10,21,10,1,14,15,1,1,6,1,21,6,6,21,1,10,10,15,10,6,14,15,14,10,22,1] 147 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block3 {x : ℕ} (lo : 179≤x) (hi : x<211) :
    Conclusion x := sound [1,14,15,21,6,1,26,1,10,1,6,35,6,14,6,33,1,35,10,15,14,6,14,1,1,1,22,1,1,6,6,1] 179 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block4 {x : ℕ} (lo : 211≤x) (hi : x<243) :
    Conclusion x := sound [1,6,10,1,1,1,14,1,1,1,6,1,6,6,6,21,1,10,10,15,10,6,14,15,14,1,22,1,21,14,6,21] 211 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block5 {x : ℕ} (lo : 243≤x) (hi : x<275) :
    Conclusion x := sound [6,26,10,33,10,1,14,1,14,15,6,1,1,21,10,21,6,1,14,15,1,10,6,1,14,1,10,21,6,10,6,15] 243 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block6 {x : ℕ} (lo : 275≤x) (hi : x<307) :
    Conclusion x := sound [1,14,10,57,1,6,14,15,21,6,26,21,22,1,15,55,26,1,6,35,21,1,6,33,1,1,6,1,1,1,6,1] 275 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block7 {x : ℕ} (lo : 307≤x) (hi : x<339) :
    Conclusion x := sound [6,6,6,1,6,10,10,15,1,14,14,15,10,1,22,1,14,1,6,21,1,1,6,1,1,6,6,15,1,1,10,15] 307 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block8 {x : ℕ} (lo : 339≤x) (hi : x<371) :
    Conclusion x := sound [10,1,6,1,14,10,6,51,1,14,10,15,10,6,14,15,14,1,22,35,1,14,6,21,1,6,10,1,21,6,14,15] 339 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block9 {x : ℕ} (lo : 371≤x) (hi : x<403) :
    Conclusion x := sound [6,1,15,33,10,14,6,1,14,15,10,1,1,22,14,15,1,6,34,35,1,1,22,1,1,1,6,21,1,6,6,21] 371 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block10 {x : ℕ} (lo : 403≤x) (hi : x<435) :
    Conclusion x := sound [10,1,10,15,14,1,6,15,21,1,6,1,21,1,6,1,6,22,6,15,1,21,10,15,10,1,14,15,14,10,6,21] 403 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block11 {x : ℕ} (lo : 435≤x) (hi : x<467) :
    Conclusion x := sound [22,14,10,1,22,33,14,15,6,22,34,1,1,1,22,33,6,1,6,1,1,10,6,21,1,6,10,15,1,6,14,15] 435 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block12 {x : ℕ} (lo : 467≤x) (hi : x<499) :
    Conclusion x := sound [1,6,15,1,26,1,15,1,6,10,6,33,1,14,10,1,1,6,14,1,6,6,35,1,6,10,15,1,6,14,15,1] 467 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block13 {x : ℕ} (lo : 499≤x) (hi : x<531) :
    Conclusion x := sound [6,15,35,1,1,15,34,1,6,6,38,21,1,1,35,21,1,1,6,1,14,1,6,21,6,10,6,15,1,1,10,15] 499 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block14 {x : ℕ} (lo : 531≤x) (hi : x<563) :
    Conclusion x := sound [14,6,6,1,21,1,10,1,1,14,6,15,1,1,10,1,1,6,6,15,6,1,10,1,1,10,6,15,6,1,10,35] 531 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block15 {x : ℕ} (lo : 563≤x) (hi : x<595) :
    Conclusion x := sound [1,10,6,1,1,6,10,33,1,6,14,1,10,6,15,33,6,1,15,1,10,1,6,21,1,15,6,1,10,1,10,15] 563 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block16 {x : ℕ} (lo : 595≤x) (hi : x<627) :
    Conclusion x := sound [6,10,6,1,10,14,10,21,6,15,14,15,10,22,26,21,14,1,22,33,1,33,6,21,22,6,10,33,1,1,14,15] 595 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block17 {x : ℕ} (lo : 627≤x) (hi : x<659) :
    Conclusion x := sound [1,6,6,1,34,6,10,1,1,1,14,15,6,6,6,51,10,10,10,35,14,14,14,1,22,26,39,21,6,1,22,35] 627 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block18 {x : ℕ} (lo : 659≤x) (hi : x<691) :
    Conclusion x := sound [10,26,6,33,1,15,10,33,33,1,14,1,22,1,6,39,1,14,6,55,10,1,10,1,14,10,6,1,6,1,10,1] 659 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block19 {x : ℕ} (lo : 691≤x) (hi : x<723) :
    Conclusion x := sound [1,21,6,15,1,1,10,1,1,1,6,15,6,1,6,21,1,1,6,15,14,6,6,1,1,10,10,1,1,6,14,1] 691 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block20 {x : ℕ} (lo : 723≤x) (hi : x<755) :
    Conclusion x := sound [6,1,22,39,6,10,6,33,10,1,10,21,1,15,6,1,21,6,10,21,6,10,14,1,1,14,15,1,6,6,22,1] 723 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block21 {x : ℕ} (lo : 755≤x) (hi : x<787) :
    Conclusion x := sound [6,1,26,21,1,14,6,39,10,1,10,21,1,1,6,15,1,1,6,21,22,6,6,15,1,1,10,1,34,6,6,1] 755 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block22 {x : ℕ} (lo : 787≤x) (hi : x<819) :
    Conclusion x := sound [6,10,10,1,6,1,14,1,1,15,6,35,1,1,10,21,1,1,6,15,14,1,6,21,22,10,6,1,21,1,10,1] 787 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block23 {x : ℕ} (lo : 819≤x) (hi : x<851) :
    Conclusion x := sound [1,21,6,15,6,6,10,33,10,10,14,15,14,1,15,21,22,1,6,21,1,22,6,35,1,1,10,15,34,6,6,1] 819 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block24 {x : ℕ} (lo : 851≤x) (hi : x<883) :
    Conclusion x := sound [33,1,10,39,6,14,6,15,1,22,10,55,1,6,14,1,1,6,26,1,1,1,15,39,6,6,6,35,1,1,10,33] 851 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block25 {x : ℕ} (lo : 883≤x) (hi : x<915) :
    Conclusion x := sound [14,6,6,15,1,10,10,1,21,6,14,1,6,1,26,33,1,1,6,1,10,6,6,1,6,10,10,15,1,14,14,1] 883 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block26 {x : ℕ} (lo : 915≤x) (hi : x<947) :
    Conclusion x := sound [1,6,22,1,6,6,22,1,1,1,15,21,1,6,6,35,1,6,10,1,1,6,14,15,6,1,15,21,10,1,6,33] 915 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block27 {x : ℕ} (lo : 947≤x) (hi : x<979) :
    Conclusion x := sound [14,14,6,1,21,1,10,15,6,1,6,15,1,1,6,39,14,6,6,1,1,10,10,15,6,6,14,1,1,10,22,35] 947 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block28 {x : ℕ} (lo : 979≤x) (hi : x<1001) :
    Conclusion x := sound [6,1,15,33,1,10,6,1,14,6,10,1,6,10,14,1,6,1,15,33,1,15] 979 (by decide +kernel) lo hi

theorem finite_bound : OMA.R_oeis_a285796_R1.H1 := by
  intro n hn hmax
  by_cases h531 : n < 531
  · by_cases h307 : n < 307
    · by_cases h179 : n < 179
      · by_cases h115 : n < 115
        · exact block0 (by omega) (by omega)
        · by_cases h147 : n < 147
          · exact block1 (by omega) (by omega)
          · exact block2 (by omega) (by omega)
      · by_cases h243 : n < 243
        · by_cases h211 : n < 211
          · exact block3 (by omega) (by omega)
          · exact block4 (by omega) (by omega)
        · by_cases h275 : n < 275
          · exact block5 (by omega) (by omega)
          · exact block6 (by omega) (by omega)
    · by_cases h403 : n < 403
      · by_cases h339 : n < 339
        · exact block7 (by omega) (by omega)
        · by_cases h371 : n < 371
          · exact block8 (by omega) (by omega)
          · exact block9 (by omega) (by omega)
      · by_cases h467 : n < 467
        · by_cases h435 : n < 435
          · exact block10 (by omega) (by omega)
          · exact block11 (by omega) (by omega)
        · by_cases h499 : n < 499
          · exact block12 (by omega) (by omega)
          · exact block13 (by omega) (by omega)
  · by_cases h755 : n < 755
    · by_cases h627 : n < 627
      · by_cases h563 : n < 563
        · exact block14 (by omega) (by omega)
        · by_cases h595 : n < 595
          · exact block15 (by omega) (by omega)
          · exact block16 (by omega) (by omega)
      · by_cases h691 : n < 691
        · by_cases h659 : n < 659
          · exact block17 (by omega) (by omega)
          · exact block18 (by omega) (by omega)
        · by_cases h723 : n < 723
          · exact block19 (by omega) (by omega)
          · exact block20 (by omega) (by omega)
    · by_cases h883 : n < 883
      · by_cases h819 : n < 819
        · by_cases h787 : n < 787
          · exact block21 (by omega) (by omega)
          · exact block22 (by omega) (by omega)
        · by_cases h851 : n < 851
          · exact block23 (by omega) (by omega)
          · exact block24 (by omega) (by omega)
      · by_cases h947 : n < 947
        · by_cases h915 : n < 915
          · exact block25 (by omega) (by omega)
          · exact block26 (by omega) (by omega)
        · by_cases h979 : n < 979
          · exact block27 (by omega) (by omega)
          · exact block28 (by omega) (by omega)
end A285796Finite

theorem OMA.solution : OMA.R_oeis_a285796_R1.H1 := A285796Finite.finite_bound
