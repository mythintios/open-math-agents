import OMAReductions.R_oeis_a287299_R1

namespace A287299Finite
open OMA.S_oeis_a287299

private def Conclusion (n : ℕ) : Prop := 0 < a n

private def test (n u : ℕ) : Bool :=
  decide (u < n+1 ∧ IsProperPrimePow u ∧ IsNonprimeSquarefree (n-u))

private theorem witness {n u : ℕ} (h : test n u = true) : Conclusion n := by
  have hv := of_decide_eq_true (p := u<n+1 ∧ IsProperPrimePow u ∧ IsNonprimeSquarefree (n-u)) h
  exact Finset.card_pos.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.1,hv.2⟩⟩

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
private theorem block0 {x : ℕ} (lo : 109≤x) (hi : x<141) :
    Conclusion x := sound [4,4,9,25,8,4,4,25,32,4,4,9,16,4,4,9,32,4,4,9,27,8,8,9,4,4,16,25,4,4,9,25] 109 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block1 {x : ℕ} (lo : 141≤x) (hi : x<173) :
    Conclusion x := sound [8,4,9,25,4,4,4,25,4,4,8,9,8,8,9,27,16,4,4,27,16,4,4,9,4,8,8,9,4,4,16,27] 141 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block2 {x : ℕ} (lo : 173≤x) (hi : x<205) :
    Conclusion x := sound [8,4,9,81,16,4,9,25,4,4,9,25,8,4,4,27,4,4,4,9,8,4,8,9,27,4,4,81,16,8,8,9] 173 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block3 {x : ℕ} (lo : 205≤x) (hi : x<237) :
    Conclusion x := sound [4,4,4,25,4,4,8,9,4,4,9,121,4,4,4,25,4,4,4,9,4,4,8,9,8,4,9,27,16,4,4,27] 205 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block4 {x : ℕ} (lo : 237≤x) (hi : x<269) :
    Conclusion x := sound [16,8,4,9,4,4,8,9,8,8,9,27,27,4,4,49,4,8,8,9,4,4,4,25,8,4,4,9,16,4,8,9] 237 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block5 {x : ℕ} (lo : 269≤x) (hi : x<301) :
    Conclusion x := sound [4,4,4,25,8,8,8,9,4,4,25,25,8,4,9,25,27,4,9,169,4,4,4,25,8,4,4,9,32,8,4,9] 269 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block6 {x : ℕ} (lo : 301≤x) (hi : x<333) :
    Conclusion x := sound [16,4,4,9,4,4,4,9,4,8,8,9,4,4,16,25,8,4,9,25,16,4,4,25,4,4,4,9,8,4,4,9] 301 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block7 {x : ℕ} (lo : 333≤x) (hi : x<365) :
    Conclusion x := sound [4,4,8,9,8,4,4,49,27,8,4,9,4,16,8,9,4,4,16,25,8,8,9,27,16,4,4,25,4,4,8,9] 333 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block8 {x : ℕ} (lo : 365≤x) (hi : x<397) :
    Conclusion x := sound [8,4,9,27,4,4,9,27,8,4,4,49,32,4,8,9,4,8,9,27,4,4,16,49,4,4,9,27,8,4,4,25] 365 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block9 {x : ℕ} (lo : 397≤x) (hi : x<429) :
    Conclusion x := sound [4,4,4,9,8,4,4,9,64,4,4,9,16,4,4,9,27,4,4,9,4,8,4,9,4,4,8,9,8,4,9,25] 397 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block10 {x : ℕ} (lo : 429≤x) (hi : x<461) :
    Conclusion x := sound [16,4,4,25,4,4,8,9,8,4,4,25,4,4,8,9,8,4,9,49,4,4,4,25,8,8,4,9,4,4,4,9] 429 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block11 {x : ℕ} (lo : 461≤x) (hi : x<493) :
    Conclusion x := sound [8,4,8,9,27,4,9,169,4,4,9,25,4,4,4,25,4,4,8,9,8,4,9,49,4,4,4,81,4,8,8,9] 461 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block12 {x : ℕ} (lo : 493≤x) (hi : x<525) :
    Conclusion x := sound [4,9,25,25,4,4,16,27,4,4,9,49,4,4,9,25,4,4,9,27,8,4,4,27,16,4,4,9,4,4,4,9] 493 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block13 {x : ℕ} (lo : 525≤x) (hi : x<557) :
    Conclusion x := sound [8,8,8,9,27,4,4,27,16,4,8,9,4,4,4,25,4,4,8,9,8,4,4,121,4,4,8,9,8,8,4,121] 525 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block14 {x : ℕ} (lo : 557≤x) (hi : x<589) :
    Conclusion x := sound [4,4,4,9,8,8,4,9,4,4,8,9,4,4,9,27,8,4,9,25,4,4,9,25,8,8,4,25,4,4,4,9] 557 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block15 {x : ℕ} (lo : 589≤x) (hi : x<621) :
    Conclusion x := sound [8,4,8,9,4,4,4,81,8,8,4,9,4,4,8,9,8,4,9,25,27,4,9,289,4,4,4,25,8,4,4,9] 589 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block16 {x : ℕ} (lo : 621≤x) (hi : x<653) :
    Conclusion x := sound [32,4,8,9,16,4,4,49,27,4,4,9,4,8,8,9,4,4,4,25,8,4,8,9,16,4,9,25,4,4,9,25] 621 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block17 {x : ℕ} (lo : 653≤x) (hi : x<685) :
    Conclusion x := sound [4,8,4,27,8,4,4,9,16,4,8,9,16,4,4,125,4,8,4,9,4,4,4,9,8,4,8,9,16,4,4,49] 653 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block18 {x : ℕ} (lo : 685≤x) (hi : x<717) :
    Conclusion x := sound [4,4,8,9,4,8,4,25,4,4,8,9,8,4,4,49,4,4,4,9,8,8,4,9,4,4,4,9,8,4,8,9] 685 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block19 {x : ℕ} (lo : 717≤x) (hi : x<749) :
    Conclusion x := sound [4,4,4,25,4,4,8,9,4,8,4,25,8,9,8,9,16,4,4,49,16,4,8,9,4,8,9,27,4,4,16,25] 717 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block20 {x : ℕ} (lo : 749≤x) (hi : x<781) :
    Conclusion x := sound [4,4,9,49,4,8,9,25,4,4,4,81,8,4,4,9,16,4,4,9,16,4,4,9,27,4,4,9,32,8,8,9] 749 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block21 {x : ℕ} (lo : 781≤x) (hi : x<813) :
    Conclusion x := sound [4,4,4,25,4,4,8,9,4,4,9,25,4,4,4,25,4,4,4,9,8,4,4,9,16,4,4,9,4,4,4,9] 781 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block22 {x : ℕ} (lo : 813≤x) (hi : x<845) :
    Conclusion x := sound [8,8,8,9,4,4,4,25,4,4,8,9,8,4,9,25,16,4,9,25,16,4,4,81,32,4,4,9,27,4,8,9] 813 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block23 {x : ℕ} (lo : 845≤x) (hi : x<877) :
    Conclusion x := sound [27,4,4,49,27,8,8,9,4,16,4,25,8,4,8,9,27,4,9,49,4,4,9,25,4,4,9,81,4,4,4,25] 845 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block24 {x : ℕ} (lo : 877≤x) (hi : x<909) :
    Conclusion x := sound [8,4,8,9,16,4,4,49,16,8,8,9,4,4,25,27,4,4,9,25,4,4,4,49,4,4,4,9,4,4,4,9] 877 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block25 {x : ℕ} (lo : 909≤x) (hi : x<941) :
    Conclusion x := sound [4,4,8,9,8,4,9,27,4,4,4,25,4,8,8,9,4,4,4,25,8,4,8,9,16,4,9,121,4,4,4,25] 909 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block26 {x : ℕ} (lo : 941≤x) (hi : x<973) :
    Conclusion x := sound [8,4,4,9,32,4,4,9,16,4,8,9,4,8,4,121,8,9,4,9,4,4,4,9,8,4,8,9,4,4,9,49] 941 (by decide +kernel) lo hi

set_option maxRecDepth 8192 in
private theorem block27 {x : ℕ} (lo : 973≤x) (hi : x<1001) :
    Conclusion x := sound [4,4,9,25,4,4,9,25,8,4,4,25,16,4,8,9,4,4,4,27,4,8,8,9,4,4,4,27] 973 (by decide +kernel) lo hi

theorem finite_bound : OMA.R_oeis_a287299_R1.H1 := by
  intro n hn hmax
  by_cases h557 : n < 557
  · by_cases h333 : n < 333
    · by_cases h205 : n < 205
      · by_cases h141 : n < 141
        · exact block0 (by omega) (by omega)
        · by_cases h173 : n < 173
          · exact block1 (by omega) (by omega)
          · exact block2 (by omega) (by omega)
      · by_cases h269 : n < 269
        · by_cases h237 : n < 237
          · exact block3 (by omega) (by omega)
          · exact block4 (by omega) (by omega)
        · by_cases h301 : n < 301
          · exact block5 (by omega) (by omega)
          · exact block6 (by omega) (by omega)
    · by_cases h429 : n < 429
      · by_cases h365 : n < 365
        · exact block7 (by omega) (by omega)
        · by_cases h397 : n < 397
          · exact block8 (by omega) (by omega)
          · exact block9 (by omega) (by omega)
      · by_cases h493 : n < 493
        · by_cases h461 : n < 461
          · exact block10 (by omega) (by omega)
          · exact block11 (by omega) (by omega)
        · by_cases h525 : n < 525
          · exact block12 (by omega) (by omega)
          · exact block13 (by omega) (by omega)
  · by_cases h781 : n < 781
    · by_cases h653 : n < 653
      · by_cases h589 : n < 589
        · exact block14 (by omega) (by omega)
        · by_cases h621 : n < 621
          · exact block15 (by omega) (by omega)
          · exact block16 (by omega) (by omega)
      · by_cases h717 : n < 717
        · by_cases h685 : n < 685
          · exact block17 (by omega) (by omega)
          · exact block18 (by omega) (by omega)
        · by_cases h749 : n < 749
          · exact block19 (by omega) (by omega)
          · exact block20 (by omega) (by omega)
    · by_cases h877 : n < 877
      · by_cases h813 : n < 813
        · exact block21 (by omega) (by omega)
        · by_cases h845 : n < 845
          · exact block22 (by omega) (by omega)
          · exact block23 (by omega) (by omega)
      · by_cases h941 : n < 941
        · by_cases h909 : n < 909
          · exact block24 (by omega) (by omega)
          · exact block25 (by omega) (by omega)
        · by_cases h973 : n < 973
          · exact block26 (by omega) (by omega)
          · exact block27 (by omega) (by omega)
end A287299Finite

theorem OMA.solution : OMA.R_oeis_a287299_R1.H1 := A287299Finite.finite_bound
