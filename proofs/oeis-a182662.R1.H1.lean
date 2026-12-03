import OMAReductions.R_oeis_a182662_R1

namespace TwinPrimeWitness

open OMA.S_oeis_a182662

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
def tally (lo c : ℕ) : ℕ → ℕ
  | 0 => c
  | k+1 => tally lo c k + if testPrime (lo+k) then 1 else 0

theorem tally_count (lo d : ℕ) : Nat.count Nat.Prime (lo+d) = tally lo (Nat.count Nat.Prime lo) d := by
  induction d with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc,Nat.count_succ,ih]; simp only [tally,testPrime_correct]

theorem count_link {lo c c' : ℕ} (d : ℕ) (hc : Nat.count Nat.Prime lo = c)
    (ht : tally lo c d = c' := by decide) : Nat.count Nat.Prime (lo+d) = c' := by
  rwa [tally_count,hc]



def Good (n : ℕ) := ¬ (n ∣ 12) → 0 < a n
def Covered (n : ℕ) := ∀ j, 1 ≤ j → j ≤ n → Good j

theorem start : Covered 0 := by intro j h h'; omega

theorem extend {n : ℕ} (h : Covered n) (hg : Good (n+1)) : Covered (n+1) := by
  intro j hj hle
  by_cases he : j=n+1
  · exact he ▸ hg
  · exact h j hj (by omega)

theorem skip {n : ℕ} (h : Covered n) (hd : n+1 ∣ 12 := by decide) : Covered (n+1) :=
  extend h (fun hn => (hn hd).elim)

def valid (n p r i : ℕ) : Bool :=
  decide (p<n ∧ n-p-1=i) && testPrime r && testPrime p &&
    testPrime (3*(p+r)-1) && testPrime (3*(p+r)+1)

theorem addRow {n r i : ℕ} (prev : Covered n) (count : Nat.count Nat.Prime r = i)
    (p : ℕ) (h : valid (n+1) p r i = true := by decide) : Covered (n+1) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,testPrime_correct] at h
  obtain ⟨⟨⟨⟨⟨hlt,hi⟩,hr⟩,hp⟩,hm⟩,hplus⟩ := h
  apply extend prev
  intro _
  unfold a
  apply (Set.ncard_pos ((Set.finite_lt_nat (n+1)).subset (fun _ hx => hx.1))).mpr
  refine ⟨p,hlt,hp,?_,?_⟩ <;> simpa only [hi,← count,Nat.nth_count hr] using (by assumption)



theorem count0 : Nat.count Nat.Prime 0 = 0 := rfl

theorem count3 : Nat.count Nat.Prime 3 = 1 := count_link 3 count0

theorem count5 : Nat.count Nat.Prime 5 = 2 := count_link 2 count3

theorem count7 : Nat.count Nat.Prime 7 = 3 := count_link 2 count5

theorem count11 : Nat.count Nat.Prime 11 = 4 := count_link 4 count7

theorem count13 : Nat.count Nat.Prime 13 = 5 := count_link 2 count11

theorem count17 : Nat.count Nat.Prime 17 = 6 := count_link 4 count13

theorem count19 : Nat.count Nat.Prime 19 = 7 := count_link 2 count17

theorem count23 : Nat.count Nat.Prime 23 = 8 := count_link 4 count19

theorem count29 : Nat.count Nat.Prime 29 = 9 := count_link 6 count23

theorem count31 : Nat.count Nat.Prime 31 = 10 := count_link 2 count29

theorem count37 : Nat.count Nat.Prime 37 = 11 := count_link 6 count31

theorem count41 : Nat.count Nat.Prime 41 = 12 := count_link 4 count37

theorem count43 : Nat.count Nat.Prime 43 = 13 := count_link 2 count41

theorem count47 : Nat.count Nat.Prime 47 = 14 := count_link 4 count43

theorem count48 : Nat.count Nat.Prime 48 = 15 := count_link 1 count47

theorem count53 : Nat.count Nat.Prime 53 = 15 := count_link 5 count48

theorem count59 : Nat.count Nat.Prime 59 = 16 := count_link 6 count53

theorem count61 : Nat.count Nat.Prime 61 = 17 := count_link 2 count59

theorem count67 : Nat.count Nat.Prime 67 = 18 := count_link 6 count61

theorem count71 : Nat.count Nat.Prime 71 = 19 := count_link 4 count67

theorem count73 : Nat.count Nat.Prime 73 = 20 := count_link 2 count71

theorem count79 : Nat.count Nat.Prime 79 = 21 := count_link 6 count73

theorem count83 : Nat.count Nat.Prime 83 = 22 := count_link 4 count79

theorem count89 : Nat.count Nat.Prime 89 = 23 := count_link 6 count83

theorem count96 : Nat.count Nat.Prime 96 = 24 := count_link 7 count89

theorem count97 : Nat.count Nat.Prime 97 = 24 := count_link 1 count96

theorem count101 : Nat.count Nat.Prime 101 = 25 := count_link 4 count97

theorem count103 : Nat.count Nat.Prime 103 = 26 := count_link 2 count101

theorem count107 : Nat.count Nat.Prime 107 = 27 := count_link 4 count103

theorem count109 : Nat.count Nat.Prime 109 = 28 := count_link 2 count107

theorem count113 : Nat.count Nat.Prime 113 = 29 := count_link 4 count109

theorem count127 : Nat.count Nat.Prime 127 = 30 := count_link 14 count113

theorem count131 : Nat.count Nat.Prime 131 = 31 := count_link 4 count127

theorem count137 : Nat.count Nat.Prime 137 = 32 := count_link 6 count131

theorem count139 : Nat.count Nat.Prime 139 = 33 := count_link 2 count137

theorem count144 : Nat.count Nat.Prime 144 = 34 := count_link 5 count139

theorem count149 : Nat.count Nat.Prime 149 = 34 := count_link 5 count144

theorem count151 : Nat.count Nat.Prime 151 = 35 := count_link 2 count149

theorem count157 : Nat.count Nat.Prime 157 = 36 := count_link 6 count151

theorem count163 : Nat.count Nat.Prime 163 = 37 := count_link 6 count157

theorem count167 : Nat.count Nat.Prime 167 = 38 := count_link 4 count163

theorem count173 : Nat.count Nat.Prime 173 = 39 := count_link 6 count167

theorem count179 : Nat.count Nat.Prime 179 = 40 := count_link 6 count173

theorem count181 : Nat.count Nat.Prime 181 = 41 := count_link 2 count179

theorem count191 : Nat.count Nat.Prime 191 = 42 := count_link 10 count181

theorem count192 : Nat.count Nat.Prime 192 = 43 := count_link 1 count191

theorem count193 : Nat.count Nat.Prime 193 = 43 := count_link 1 count192

theorem count197 : Nat.count Nat.Prime 197 = 44 := count_link 4 count193

theorem count199 : Nat.count Nat.Prime 199 = 45 := count_link 2 count197

theorem count211 : Nat.count Nat.Prime 211 = 46 := count_link 12 count199

theorem count223 : Nat.count Nat.Prime 223 = 47 := count_link 12 count211

theorem count227 : Nat.count Nat.Prime 227 = 48 := count_link 4 count223

theorem count229 : Nat.count Nat.Prime 229 = 49 := count_link 2 count227

theorem count233 : Nat.count Nat.Prime 233 = 50 := count_link 4 count229

theorem count239 : Nat.count Nat.Prime 239 = 51 := count_link 6 count233

theorem count240 : Nat.count Nat.Prime 240 = 52 := count_link 1 count239

theorem count241 : Nat.count Nat.Prime 241 = 52 := count_link 1 count240

theorem count251 : Nat.count Nat.Prime 251 = 53 := count_link 10 count241

theorem count257 : Nat.count Nat.Prime 257 = 54 := count_link 6 count251

theorem count263 : Nat.count Nat.Prime 263 = 55 := count_link 6 count257

theorem count269 : Nat.count Nat.Prime 269 = 56 := count_link 6 count263

theorem count271 : Nat.count Nat.Prime 271 = 57 := count_link 2 count269

theorem count277 : Nat.count Nat.Prime 277 = 58 := count_link 6 count271

theorem count281 : Nat.count Nat.Prime 281 = 59 := count_link 4 count277

theorem count283 : Nat.count Nat.Prime 283 = 60 := count_link 2 count281

theorem count288 : Nat.count Nat.Prime 288 = 61 := count_link 5 count283

theorem count293 : Nat.count Nat.Prime 293 = 61 := count_link 5 count288

theorem count307 : Nat.count Nat.Prime 307 = 62 := count_link 14 count293

theorem count311 : Nat.count Nat.Prime 311 = 63 := count_link 4 count307

theorem count313 : Nat.count Nat.Prime 313 = 64 := count_link 2 count311

theorem count317 : Nat.count Nat.Prime 317 = 65 := count_link 4 count313

theorem count331 : Nat.count Nat.Prime 331 = 66 := count_link 14 count317

theorem count336 : Nat.count Nat.Prime 336 = 67 := count_link 5 count331

theorem count337 : Nat.count Nat.Prime 337 = 67 := count_link 1 count336

theorem count347 : Nat.count Nat.Prime 347 = 68 := count_link 10 count337

theorem count349 : Nat.count Nat.Prime 349 = 69 := count_link 2 count347

theorem count353 : Nat.count Nat.Prime 353 = 70 := count_link 4 count349

theorem count359 : Nat.count Nat.Prime 359 = 71 := count_link 6 count353

theorem count367 : Nat.count Nat.Prime 367 = 72 := count_link 8 count359

theorem count373 : Nat.count Nat.Prime 373 = 73 := count_link 6 count367

theorem count379 : Nat.count Nat.Prime 379 = 74 := count_link 6 count373

theorem count383 : Nat.count Nat.Prime 383 = 75 := count_link 4 count379

theorem count384 : Nat.count Nat.Prime 384 = 76 := count_link 1 count383

theorem count389 : Nat.count Nat.Prime 389 = 76 := count_link 5 count384

theorem count397 : Nat.count Nat.Prime 397 = 77 := count_link 8 count389

theorem count401 : Nat.count Nat.Prime 401 = 78 := count_link 4 count397

theorem count409 : Nat.count Nat.Prime 409 = 79 := count_link 8 count401

theorem count419 : Nat.count Nat.Prime 419 = 80 := count_link 10 count409

theorem count421 : Nat.count Nat.Prime 421 = 81 := count_link 2 count419

theorem count431 : Nat.count Nat.Prime 431 = 82 := count_link 10 count421

theorem count432 : Nat.count Nat.Prime 432 = 83 := count_link 1 count431

theorem count433 : Nat.count Nat.Prime 433 = 83 := count_link 1 count432

theorem count439 : Nat.count Nat.Prime 439 = 84 := count_link 6 count433

theorem count443 : Nat.count Nat.Prime 443 = 85 := count_link 4 count439

theorem count449 : Nat.count Nat.Prime 449 = 86 := count_link 6 count443

theorem count457 : Nat.count Nat.Prime 457 = 87 := count_link 8 count449

theorem count461 : Nat.count Nat.Prime 461 = 88 := count_link 4 count457

theorem count463 : Nat.count Nat.Prime 463 = 89 := count_link 2 count461

theorem count467 : Nat.count Nat.Prime 467 = 90 := count_link 4 count463

theorem count479 : Nat.count Nat.Prime 479 = 91 := count_link 12 count467

theorem count480 : Nat.count Nat.Prime 480 = 92 := count_link 1 count479

theorem count487 : Nat.count Nat.Prime 487 = 92 := count_link 7 count480

theorem count491 : Nat.count Nat.Prime 491 = 93 := count_link 4 count487

theorem count499 : Nat.count Nat.Prime 499 = 94 := count_link 8 count491

theorem count503 : Nat.count Nat.Prime 503 = 95 := count_link 4 count499

theorem count509 : Nat.count Nat.Prime 509 = 96 := count_link 6 count503

theorem count521 : Nat.count Nat.Prime 521 = 97 := count_link 12 count509

theorem count523 : Nat.count Nat.Prime 523 = 98 := count_link 2 count521

theorem count528 : Nat.count Nat.Prime 528 = 99 := count_link 5 count523

theorem count541 : Nat.count Nat.Prime 541 = 99 := count_link 13 count528

theorem count547 : Nat.count Nat.Prime 547 = 100 := count_link 6 count541

theorem count557 : Nat.count Nat.Prime 557 = 101 := count_link 10 count547

theorem count563 : Nat.count Nat.Prime 563 = 102 := count_link 6 count557

theorem count569 : Nat.count Nat.Prime 569 = 103 := count_link 6 count563

theorem count571 : Nat.count Nat.Prime 571 = 104 := count_link 2 count569

theorem count576 : Nat.count Nat.Prime 576 = 105 := count_link 5 count571

theorem count577 : Nat.count Nat.Prime 577 = 105 := count_link 1 count576

theorem count587 : Nat.count Nat.Prime 587 = 106 := count_link 10 count577

theorem count593 : Nat.count Nat.Prime 593 = 107 := count_link 6 count587

theorem count599 : Nat.count Nat.Prime 599 = 108 := count_link 6 count593

theorem count601 : Nat.count Nat.Prime 601 = 109 := count_link 2 count599

theorem count607 : Nat.count Nat.Prime 607 = 110 := count_link 6 count601

theorem count613 : Nat.count Nat.Prime 613 = 111 := count_link 6 count607

theorem count617 : Nat.count Nat.Prime 617 = 112 := count_link 4 count613

theorem count619 : Nat.count Nat.Prime 619 = 113 := count_link 2 count617

theorem count624 : Nat.count Nat.Prime 624 = 114 := count_link 5 count619

theorem count631 : Nat.count Nat.Prime 631 = 114 := count_link 7 count624

theorem count641 : Nat.count Nat.Prime 641 = 115 := count_link 10 count631

theorem count643 : Nat.count Nat.Prime 643 = 116 := count_link 2 count641

theorem count647 : Nat.count Nat.Prime 647 = 117 := count_link 4 count643

theorem count653 : Nat.count Nat.Prime 653 = 118 := count_link 6 count647

theorem count659 : Nat.count Nat.Prime 659 = 119 := count_link 6 count653

theorem count661 : Nat.count Nat.Prime 661 = 120 := count_link 2 count659

theorem count672 : Nat.count Nat.Prime 672 = 121 := count_link 11 count661

theorem count673 : Nat.count Nat.Prime 673 = 121 := count_link 1 count672

theorem count677 : Nat.count Nat.Prime 677 = 122 := count_link 4 count673

theorem count683 : Nat.count Nat.Prime 683 = 123 := count_link 6 count677

theorem count691 : Nat.count Nat.Prime 691 = 124 := count_link 8 count683

theorem count701 : Nat.count Nat.Prime 701 = 125 := count_link 10 count691

theorem count709 : Nat.count Nat.Prime 709 = 126 := count_link 8 count701

theorem count719 : Nat.count Nat.Prime 719 = 127 := count_link 10 count709

theorem count720 : Nat.count Nat.Prime 720 = 128 := count_link 1 count719

theorem count727 : Nat.count Nat.Prime 727 = 128 := count_link 7 count720

theorem count733 : Nat.count Nat.Prime 733 = 129 := count_link 6 count727

theorem count739 : Nat.count Nat.Prime 739 = 130 := count_link 6 count733

theorem count743 : Nat.count Nat.Prime 743 = 131 := count_link 4 count739

theorem count751 : Nat.count Nat.Prime 751 = 132 := count_link 8 count743

theorem count757 : Nat.count Nat.Prime 757 = 133 := count_link 6 count751

theorem count761 : Nat.count Nat.Prime 761 = 134 := count_link 4 count757

theorem count768 : Nat.count Nat.Prime 768 = 135 := count_link 7 count761

theorem count769 : Nat.count Nat.Prime 769 = 135 := count_link 1 count768

theorem count773 : Nat.count Nat.Prime 773 = 136 := count_link 4 count769

theorem count787 : Nat.count Nat.Prime 787 = 137 := count_link 14 count773

theorem count797 : Nat.count Nat.Prime 797 = 138 := count_link 10 count787

theorem count809 : Nat.count Nat.Prime 809 = 139 := count_link 12 count797

theorem count811 : Nat.count Nat.Prime 811 = 140 := count_link 2 count809

theorem count816 : Nat.count Nat.Prime 816 = 141 := count_link 5 count811

theorem count821 : Nat.count Nat.Prime 821 = 141 := count_link 5 count816

theorem count823 : Nat.count Nat.Prime 823 = 142 := count_link 2 count821

theorem count827 : Nat.count Nat.Prime 827 = 143 := count_link 4 count823

theorem count839 : Nat.count Nat.Prime 839 = 145 := count_link 12 count827

theorem count853 : Nat.count Nat.Prime 853 = 146 := count_link 14 count839

theorem count857 : Nat.count Nat.Prime 857 = 147 := count_link 4 count853

theorem count859 : Nat.count Nat.Prime 859 = 148 := count_link 2 count857

theorem count863 : Nat.count Nat.Prime 863 = 149 := count_link 4 count859

theorem count864 : Nat.count Nat.Prime 864 = 150 := count_link 1 count863

theorem count877 : Nat.count Nat.Prime 877 = 150 := count_link 13 count864

theorem count881 : Nat.count Nat.Prime 881 = 151 := count_link 4 count877

theorem count883 : Nat.count Nat.Prime 883 = 152 := count_link 2 count881

theorem count887 : Nat.count Nat.Prime 887 = 153 := count_link 4 count883

theorem count907 : Nat.count Nat.Prime 907 = 154 := count_link 20 count887

theorem count911 : Nat.count Nat.Prime 911 = 155 := count_link 4 count907

theorem count912 : Nat.count Nat.Prime 912 = 156 := count_link 1 count911

theorem count919 : Nat.count Nat.Prime 919 = 156 := count_link 7 count912

theorem count929 : Nat.count Nat.Prime 929 = 157 := count_link 10 count919

theorem count937 : Nat.count Nat.Prime 937 = 158 := count_link 8 count929

theorem count941 : Nat.count Nat.Prime 941 = 159 := count_link 4 count937

theorem count947 : Nat.count Nat.Prime 947 = 160 := count_link 6 count941

theorem count953 : Nat.count Nat.Prime 953 = 161 := count_link 6 count947

theorem count960 : Nat.count Nat.Prime 960 = 162 := count_link 7 count953

theorem count967 : Nat.count Nat.Prime 967 = 162 := count_link 7 count960

theorem count971 : Nat.count Nat.Prime 971 = 163 := count_link 4 count967

theorem count977 : Nat.count Nat.Prime 977 = 164 := count_link 6 count971

theorem count983 : Nat.count Nat.Prime 983 = 165 := count_link 6 count977

theorem count991 : Nat.count Nat.Prime 991 = 166 := count_link 8 count983

theorem count997 : Nat.count Nat.Prime 997 = 167 := count_link 6 count991

theorem count1008 : Nat.count Nat.Prime 1008 = 168 := count_link 11 count997

theorem count1009 : Nat.count Nat.Prime 1009 = 168 := count_link 1 count1008

theorem count1013 : Nat.count Nat.Prime 1013 = 169 := count_link 4 count1009

theorem count1031 : Nat.count Nat.Prime 1031 = 172 := count_link 18 count1013

theorem count1033 : Nat.count Nat.Prime 1033 = 173 := count_link 2 count1031

theorem count1039 : Nat.count Nat.Prime 1039 = 174 := count_link 6 count1033

theorem count1049 : Nat.count Nat.Prime 1049 = 175 := count_link 10 count1039

theorem count1051 : Nat.count Nat.Prime 1051 = 176 := count_link 2 count1049

theorem count1056 : Nat.count Nat.Prime 1056 = 177 := count_link 5 count1051

theorem count1061 : Nat.count Nat.Prime 1061 = 177 := count_link 5 count1056

theorem count1063 : Nat.count Nat.Prime 1063 = 178 := count_link 2 count1061

theorem count1087 : Nat.count Nat.Prime 1087 = 180 := count_link 24 count1063

theorem count1093 : Nat.count Nat.Prime 1093 = 182 := count_link 6 count1087

theorem count1097 : Nat.count Nat.Prime 1097 = 183 := count_link 4 count1093

theorem count1103 : Nat.count Nat.Prime 1103 = 184 := count_link 6 count1097

theorem count1104 : Nat.count Nat.Prime 1104 = 185 := count_link 1 count1103

theorem count1109 : Nat.count Nat.Prime 1109 = 185 := count_link 5 count1104

theorem count1117 : Nat.count Nat.Prime 1117 = 186 := count_link 8 count1109

theorem count1123 : Nat.count Nat.Prime 1123 = 187 := count_link 6 count1117

theorem count1129 : Nat.count Nat.Prime 1129 = 188 := count_link 6 count1123

theorem count1151 : Nat.count Nat.Prime 1151 = 189 := count_link 22 count1129

theorem count1152 : Nat.count Nat.Prime 1152 = 190 := count_link 1 count1151

theorem count1153 : Nat.count Nat.Prime 1153 = 190 := count_link 1 count1152

theorem count1163 : Nat.count Nat.Prime 1163 = 191 := count_link 10 count1153

theorem count1171 : Nat.count Nat.Prime 1171 = 192 := count_link 8 count1163

theorem count1187 : Nat.count Nat.Prime 1187 = 194 := count_link 16 count1171

theorem count1200 : Nat.count Nat.Prime 1200 = 196 := count_link 13 count1187

theorem count1201 : Nat.count Nat.Prime 1201 = 196 := count_link 1 count1200

theorem count1213 : Nat.count Nat.Prime 1213 = 197 := count_link 12 count1201

theorem count1217 : Nat.count Nat.Prime 1217 = 198 := count_link 4 count1213

theorem count1223 : Nat.count Nat.Prime 1223 = 199 := count_link 6 count1217

theorem count1231 : Nat.count Nat.Prime 1231 = 201 := count_link 8 count1223

theorem count1237 : Nat.count Nat.Prime 1237 = 202 := count_link 6 count1231

theorem count1248 : Nat.count Nat.Prime 1248 = 203 := count_link 11 count1237

theorem count1249 : Nat.count Nat.Prime 1249 = 203 := count_link 1 count1248

theorem count1277 : Nat.count Nat.Prime 1277 = 205 := count_link 28 count1249

theorem count1279 : Nat.count Nat.Prime 1279 = 206 := count_link 2 count1277

theorem count1283 : Nat.count Nat.Prime 1283 = 207 := count_link 4 count1279

theorem count1289 : Nat.count Nat.Prime 1289 = 208 := count_link 6 count1283

theorem count1296 : Nat.count Nat.Prime 1296 = 210 := count_link 7 count1289

theorem count1297 : Nat.count Nat.Prime 1297 = 210 := count_link 1 count1296

theorem count1303 : Nat.count Nat.Prime 1303 = 212 := count_link 6 count1297

theorem count1307 : Nat.count Nat.Prime 1307 = 213 := count_link 4 count1303

theorem count1321 : Nat.count Nat.Prime 1321 = 215 := count_link 14 count1307

theorem count1327 : Nat.count Nat.Prime 1327 = 216 := count_link 6 count1321

theorem count1344 : Nat.count Nat.Prime 1344 = 217 := count_link 17 count1327

theorem count1361 : Nat.count Nat.Prime 1361 = 217 := count_link 17 count1344

theorem count1367 : Nat.count Nat.Prime 1367 = 218 := count_link 6 count1361

theorem count1392 : Nat.count Nat.Prime 1392 = 221 := count_link 25 count1367

theorem count1409 : Nat.count Nat.Prime 1409 = 222 := count_link 17 count1392

theorem count1423 : Nat.count Nat.Prime 1423 = 223 := count_link 14 count1409

theorem count1433 : Nat.count Nat.Prime 1433 = 226 := count_link 10 count1423

theorem count1439 : Nat.count Nat.Prime 1439 = 227 := count_link 6 count1433

theorem count1440 : Nat.count Nat.Prime 1440 = 228 := count_link 1 count1439

theorem count1451 : Nat.count Nat.Prime 1451 = 229 := count_link 11 count1440

theorem count1453 : Nat.count Nat.Prime 1453 = 230 := count_link 2 count1451

theorem count1459 : Nat.count Nat.Prime 1459 = 231 := count_link 6 count1453

theorem count1487 : Nat.count Nat.Prime 1487 = 235 := count_link 28 count1459

theorem count1488 : Nat.count Nat.Prime 1488 = 236 := count_link 1 count1487

theorem count1493 : Nat.count Nat.Prime 1493 = 237 := count_link 5 count1488

theorem count1499 : Nat.count Nat.Prime 1499 = 238 := count_link 6 count1493

theorem count1511 : Nat.count Nat.Prime 1511 = 239 := count_link 12 count1499

theorem count1523 : Nat.count Nat.Prime 1523 = 240 := count_link 12 count1511

theorem count1536 : Nat.count Nat.Prime 1536 = 242 := count_link 13 count1523

theorem count1543 : Nat.count Nat.Prime 1543 = 242 := count_link 7 count1536

theorem count1567 : Nat.count Nat.Prime 1567 = 246 := count_link 24 count1543

theorem count1584 : Nat.count Nat.Prime 1584 = 250 := count_link 17 count1567

theorem count1597 : Nat.count Nat.Prime 1597 = 250 := count_link 13 count1584

theorem count1607 : Nat.count Nat.Prime 1607 = 252 := count_link 10 count1597

theorem count1609 : Nat.count Nat.Prime 1609 = 253 := count_link 2 count1607

theorem count1613 : Nat.count Nat.Prime 1613 = 254 := count_link 4 count1609

theorem count1619 : Nat.count Nat.Prime 1619 = 255 := count_link 6 count1613

theorem count1621 : Nat.count Nat.Prime 1621 = 256 := count_link 2 count1619

theorem count1632 : Nat.count Nat.Prime 1632 = 258 := count_link 11 count1621

theorem count1637 : Nat.count Nat.Prime 1637 = 258 := count_link 5 count1632

theorem count1657 : Nat.count Nat.Prime 1657 = 259 := count_link 20 count1637

theorem count1667 : Nat.count Nat.Prime 1667 = 261 := count_link 10 count1657

theorem count1669 : Nat.count Nat.Prime 1669 = 262 := count_link 2 count1667

theorem count1680 : Nat.count Nat.Prime 1680 = 263 := count_link 11 count1669

theorem count1699 : Nat.count Nat.Prime 1699 = 265 := count_link 19 count1680

theorem count1728 : Nat.count Nat.Prime 1728 = 269 := count_link 29 count1699

theorem count1741 : Nat.count Nat.Prime 1741 = 270 := count_link 13 count1728

theorem count1753 : Nat.count Nat.Prime 1753 = 272 := count_link 12 count1741

theorem count1759 : Nat.count Nat.Prime 1759 = 273 := count_link 6 count1753

theorem count1776 : Nat.count Nat.Prime 1776 = 274 := count_link 17 count1759

theorem count1777 : Nat.count Nat.Prime 1777 = 274 := count_link 1 count1776

theorem count1783 : Nat.count Nat.Prime 1783 = 275 := count_link 6 count1777

theorem count1787 : Nat.count Nat.Prime 1787 = 276 := count_link 4 count1783

theorem count1811 : Nat.count Nat.Prime 1811 = 279 := count_link 24 count1787

theorem count1823 : Nat.count Nat.Prime 1823 = 280 := count_link 12 count1811

theorem count1824 : Nat.count Nat.Prime 1824 = 281 := count_link 1 count1823

theorem count1871 : Nat.count Nat.Prime 1871 = 285 := count_link 47 count1824

theorem count1872 : Nat.count Nat.Prime 1872 = 286 := count_link 1 count1871

theorem count1877 : Nat.count Nat.Prime 1877 = 287 := count_link 5 count1872

theorem count1889 : Nat.count Nat.Prime 1889 = 289 := count_link 12 count1877

theorem count1907 : Nat.count Nat.Prime 1907 = 291 := count_link 18 count1889

theorem count1920 : Nat.count Nat.Prime 1920 = 293 := count_link 13 count1907

theorem count1968 : Nat.count Nat.Prime 1968 = 297 := count_link 48 count1920

theorem count1973 : Nat.count Nat.Prime 1973 = 297 := count_link 5 count1968

theorem count1993 : Nat.count Nat.Prime 1993 = 300 := count_link 20 count1973

theorem count2016 : Nat.count Nat.Prime 2016 = 305 := count_link 23 count1993

theorem count2017 : Nat.count Nat.Prime 2017 = 305 := count_link 1 count2016

theorem count2027 : Nat.count Nat.Prime 2027 = 306 := count_link 10 count2017

theorem count2029 : Nat.count Nat.Prime 2029 = 307 := count_link 2 count2027

theorem count2039 : Nat.count Nat.Prime 2039 = 308 := count_link 10 count2029

theorem count2053 : Nat.count Nat.Prime 2053 = 309 := count_link 14 count2039

theorem count2064 : Nat.count Nat.Prime 2064 = 311 := count_link 11 count2053

theorem count2099 : Nat.count Nat.Prime 2099 = 316 := count_link 35 count2064

theorem count2112 : Nat.count Nat.Prime 2112 = 318 := count_link 13 count2099

theorem count2153 : Nat.count Nat.Prime 2153 = 324 := count_link 41 count2112

theorem count2160 : Nat.count Nat.Prime 2160 = 325 := count_link 7 count2153

theorem count2179 : Nat.count Nat.Prime 2179 = 326 := count_link 19 count2160

theorem count2208 : Nat.count Nat.Prime 2208 = 329 := count_link 29 count2179

theorem count2221 : Nat.count Nat.Prime 2221 = 330 := count_link 13 count2208

theorem count2237 : Nat.count Nat.Prime 2237 = 331 := count_link 16 count2221

theorem count2239 : Nat.count Nat.Prime 2239 = 332 := count_link 2 count2237

theorem count2256 : Nat.count Nat.Prime 2256 = 335 := count_link 17 count2239

theorem count2281 : Nat.count Nat.Prime 2281 = 338 := count_link 25 count2256

theorem count2304 : Nat.count Nat.Prime 2304 = 342 := count_link 23 count2281

theorem count2339 : Nat.count Nat.Prime 2339 = 345 := count_link 35 count2304

theorem count2351 : Nat.count Nat.Prime 2351 = 348 := count_link 12 count2339

theorem count2352 : Nat.count Nat.Prime 2352 = 349 := count_link 1 count2351

theorem count2357 : Nat.count Nat.Prime 2357 = 349 := count_link 5 count2352

theorem count2400 : Nat.count Nat.Prime 2400 = 357 := count_link 43 count2357

theorem count2437 : Nat.count Nat.Prime 2437 = 360 := count_link 37 count2400

theorem count2448 : Nat.count Nat.Prime 2448 = 363 := count_link 11 count2437

theorem count2496 : Nat.count Nat.Prime 2496 = 367 := count_link 48 count2448

theorem count2539 : Nat.count Nat.Prime 2539 = 370 := count_link 43 count2496

theorem count2544 : Nat.count Nat.Prime 2544 = 372 := count_link 5 count2539

theorem count2592 : Nat.count Nat.Prime 2592 = 377 := count_link 48 count2544

theorem count2633 : Nat.count Nat.Prime 2633 = 381 := count_link 41 count2592

theorem count2640 : Nat.count Nat.Prime 2640 = 382 := count_link 7 count2633

theorem count2671 : Nat.count Nat.Prime 2671 = 386 := count_link 31 count2640

theorem count2688 : Nat.count Nat.Prime 2688 = 390 := count_link 17 count2671

theorem count2699 : Nat.count Nat.Prime 2699 = 392 := count_link 11 count2688

theorem count2713 : Nat.count Nat.Prime 2713 = 395 := count_link 14 count2699

theorem count2736 : Nat.count Nat.Prime 2736 = 399 := count_link 23 count2713

theorem count2784 : Nat.count Nat.Prime 2784 = 404 := count_link 48 count2736

theorem count2832 : Nat.count Nat.Prime 2832 = 410 := count_link 48 count2784

theorem count2857 : Nat.count Nat.Prime 2857 = 414 := count_link 25 count2832

theorem count2880 : Nat.count Nat.Prime 2880 = 417 := count_link 23 count2857

theorem count2928 : Nat.count Nat.Prime 2928 = 423 := count_link 48 count2880

theorem count2957 : Nat.count Nat.Prime 2957 = 425 := count_link 29 count2928

theorem count2976 : Nat.count Nat.Prime 2976 = 429 := count_link 19 count2957

theorem count3023 : Nat.count Nat.Prime 3023 = 433 := count_link 47 count2976

theorem count3024 : Nat.count Nat.Prime 3024 = 434 := count_link 1 count3023

theorem count3072 : Nat.count Nat.Prime 3072 = 439 := count_link 48 count3024

theorem count3083 : Nat.count Nat.Prime 3083 = 440 := count_link 11 count3072

theorem count3120 : Nat.count Nat.Prime 3120 = 444 := count_link 37 count3083

theorem count3168 : Nat.count Nat.Prime 3168 = 448 := count_link 48 count3120

theorem count3203 : Nat.count Nat.Prime 3203 = 452 := count_link 35 count3168

theorem count3216 : Nat.count Nat.Prime 3216 = 454 := count_link 13 count3203

theorem count3264 : Nat.count Nat.Prime 3264 = 461 := count_link 48 count3216

theorem count3312 : Nat.count Nat.Prime 3312 = 465 := count_link 48 count3264

theorem count3360 : Nat.count Nat.Prime 3360 = 473 := count_link 48 count3312

theorem count3407 : Nat.count Nat.Prime 3407 = 478 := count_link 47 count3360

theorem count3408 : Nat.count Nat.Prime 3408 = 479 := count_link 1 count3407

theorem count3456 : Nat.count Nat.Prime 3456 = 482 := count_link 48 count3408

theorem count3504 : Nat.count Nat.Prime 3504 = 489 := count_link 48 count3456

theorem count3552 : Nat.count Nat.Prime 3552 = 497 := count_link 48 count3504

theorem count3600 : Nat.count Nat.Prime 3600 = 503 := count_link 48 count3552

theorem count3637 : Nat.count Nat.Prime 3637 = 508 := count_link 37 count3600

theorem count3648 : Nat.count Nat.Prime 3648 = 510 := count_link 11 count3637

theorem count3696 : Nat.count Nat.Prime 3696 = 515 := count_link 48 count3648

theorem count3744 : Nat.count Nat.Prime 3744 = 522 := count_link 48 count3696

theorem count3792 : Nat.count Nat.Prime 3792 = 526 := count_link 48 count3744

theorem count3840 : Nat.count Nat.Prime 3840 = 532 := count_link 48 count3792

theorem count3888 : Nat.count Nat.Prime 3888 = 538 := count_link 48 count3840

theorem count3936 : Nat.count Nat.Prime 3936 = 546 := count_link 48 count3888

theorem count3984 : Nat.count Nat.Prime 3984 = 549 := count_link 48 count3936

theorem count4032 : Nat.count Nat.Prime 4032 = 557 := count_link 48 count3984

theorem count4079 : Nat.count Nat.Prime 4079 = 561 := count_link 47 count4032

theorem count4080 : Nat.count Nat.Prime 4080 = 562 := count_link 1 count4079

theorem count4128 : Nat.count Nat.Prime 4128 = 567 := count_link 48 count4080

theorem count4176 : Nat.count Nat.Prime 4176 = 573 := count_link 48 count4128

theorem count4224 : Nat.count Nat.Prime 4224 = 578 := count_link 48 count4176

theorem count4272 : Nat.count Nat.Prime 4272 = 586 := count_link 48 count4224

theorem count4320 : Nat.count Nat.Prime 4320 = 590 := count_link 48 count4272

theorem count4368 : Nat.count Nat.Prime 4368 = 596 := count_link 48 count4320

theorem count4416 : Nat.count Nat.Prime 4416 = 600 := count_link 48 count4368

theorem count4464 : Nat.count Nat.Prime 4464 = 607 := count_link 48 count4416

theorem count4512 : Nat.count Nat.Prime 4512 = 611 := count_link 48 count4464

theorem count4560 : Nat.count Nat.Prime 4560 = 617 := count_link 48 count4512

theorem count4608 : Nat.count Nat.Prime 4608 = 623 := count_link 48 count4560

theorem count4656 : Nat.count Nat.Prime 4656 = 629 := count_link 48 count4608

theorem count4704 : Nat.count Nat.Prime 4704 = 635 := count_link 48 count4656

theorem count4752 : Nat.count Nat.Prime 4752 = 640 := count_link 48 count4704

theorem count4783 : Nat.count Nat.Prime 4783 = 641 := count_link 31 count4752

theorem covered1 : Covered 1 := skip start

theorem covered2 : Covered 2 := skip covered1

theorem covered3 : Covered 3 := skip covered2

theorem covered4 : Covered 4 := skip covered3

theorem covered5 : Covered 5 := addRow covered4 count3 3

theorem covered6 : Covered 6 := skip covered5

theorem covered7 : Covered 7 := addRow covered6 count7 3

theorem covered8 : Covered 8 := addRow covered7 count5 5

theorem covered9 : Covered 9 := addRow covered8 count3 7

theorem covered10 : Covered 10 := addRow covered9 count17 3

theorem covered11 : Covered 11 := addRow covered10 count7 7

theorem covered12 : Covered 12 := skip covered11

theorem covered13 : Covered 13 := addRow covered12 count3 11

theorem covered14 : Covered 14 := addRow covered13 count17 7

theorem covered15 : Covered 15 := addRow covered14 count29 5

theorem covered16 : Covered 16 := addRow covered15 count31 5

theorem covered17 : Covered 17 := addRow covered16 count7 13

theorem covered18 : Covered 18 := addRow covered17 count11 13

theorem covered19 : Covered 19 := addRow covered18 count3 17

theorem covered20 : Covered 20 := addRow covered19 count23 11

theorem covered21 : Covered 21 := addRow covered20 count7 17

theorem covered22 : Covered 22 := addRow covered21 count5 19

theorem covered23 : Covered 23 := addRow covered22 count53 7

theorem covered24 : Covered 24 := addRow covered23 count17 17

theorem covered25 : Covered 25 := addRow covered24 count19 17

theorem covered26 : Covered 26 := addRow covered25 count17 19

theorem covered27 : Covered 27 := addRow covered26 count29 17

theorem covered28 : Covered 28 := addRow covered27 count11 23

theorem covered29 : Covered 29 := addRow covered28 count13 23

theorem covered30 : Covered 30 := addRow covered29 count31 19

theorem covered31 : Covered 31 := addRow covered30 count43 17

theorem covered32 : Covered 32 := addRow covered31 count5 29

theorem covered33 : Covered 33 := addRow covered32 count3 31

theorem covered34 : Covered 34 := addRow covered33 count5 31

theorem covered35 : Covered 35 := addRow covered34 count37 23

theorem covered36 : Covered 36 := addRow covered35 count17 29

theorem covered37 : Covered 37 := addRow covered36 count43 23

theorem covered38 : Covered 38 := addRow covered37 count73 17

theorem covered39 : Covered 39 := addRow covered38 count19 31

theorem covered40 : Covered 40 := addRow covered39 count31 29

theorem covered41 : Covered 41 := addRow covered40 count29 31

theorem covered42 : Covered 42 := addRow covered41 count67 23

theorem covered43 : Covered 43 := addRow covered42 count13 37

theorem covered44 : Covered 44 := addRow covered43 count5 41

theorem covered45 : Covered 45 := addRow covered44 count3 43

theorem covered46 : Covered 46 := addRow covered45 count23 37

theorem covered47 : Covered 47 := addRow covered46 count7 43

theorem covered48 : Covered 48 := addRow covered47 count59 31

theorem covered49 : Covered 49 := addRow covered48 count3 47

theorem covered50 : Covered 50 := addRow covered49 count17 43

theorem covered51 : Covered 51 := addRow covered50 count43 37

theorem covered52 : Covered 52 := addRow covered51 count23 43

theorem covered53 : Covered 53 := addRow covered52 count13 47

theorem covered54 : Covered 54 := addRow covered53 count17 47

theorem covered55 : Covered 55 := addRow covered54 count19 47

theorem covered56 : Covered 56 := addRow covered55 count67 37

theorem covered57 : Covered 57 := addRow covered56 count7 53

theorem covered58 : Covered 58 := addRow covered57 count11 53

theorem covered59 : Covered 59 := addRow covered58 count13 53

theorem covered60 : Covered 60 := addRow covered59 count109 31

theorem covered61 : Covered 61 := addRow covered60 count43 47

theorem covered62 : Covered 62 := addRow covered61 count5 59

theorem covered63 : Covered 63 := addRow covered62 count3 61

theorem covered64 : Covered 64 := addRow covered63 count5 61

theorem covered65 : Covered 65 := addRow covered64 count37 53

theorem covered66 : Covered 66 := addRow covered65 count17 59

theorem covered67 : Covered 67 := addRow covered66 count263 11

theorem covered68 : Covered 68 := addRow covered67 count97 43

theorem covered69 : Covered 69 := addRow covered68 count19 61

theorem covered70 : Covered 70 := addRow covered69 count31 59

theorem covered71 : Covered 71 := addRow covered70 count29 61

theorem covered72 : Covered 72 := addRow covered71 count97 47

theorem covered73 : Covered 73 := addRow covered72 count13 67

theorem covered74 : Covered 74 := addRow covered73 count5 71

theorem covered75 : Covered 75 := addRow covered74 count3 73

theorem covered76 : Covered 76 := addRow covered75 count23 67

theorem covered77 : Covered 77 := addRow covered76 count7 73

theorem covered78 : Covered 78 := addRow covered77 count127 47

theorem covered79 : Covered 79 := addRow covered78 count19 71

theorem covered80 : Covered 80 := addRow covered79 count17 73

theorem covered81 : Covered 81 := addRow covered80 count163 43

theorem covered82 : Covered 82 := addRow covered81 count179 41

theorem covered83 : Covered 83 := addRow covered82 count79 61

theorem covered84 : Covered 84 := addRow covered83 count11 79

theorem covered85 : Covered 85 := addRow covered84 count337 17

theorem covered86 : Covered 86 := addRow covered85 count137 53

theorem covered87 : Covered 87 := addRow covered86 count7 83

theorem covered88 : Covered 88 := addRow covered87 count11 83

theorem covered89 : Covered 89 := addRow covered88 count239 37

theorem covered90 : Covered 90 := addRow covered89 count331 23

theorem covered91 : Covered 91 := addRow covered90 count37 79

theorem covered92 : Covered 92 := addRow covered91 count5 89

theorem covered93 : Covered 93 := addRow covered92 count71 73

theorem covered94 : Covered 94 := addRow covered93 count83 71

theorem covered95 : Covered 95 := addRow covered94 count107 67

theorem covered96 : Covered 96 := addRow covered95 count227 47

theorem covered97 : Covered 97 := addRow covered96 count61 79

theorem covered98 : Covered 98 := addRow covered97 count103 71

theorem covered99 : Covered 99 := addRow covered98 count101 73

theorem covered100 : Covered 100 := addRow covered99 count307 37

theorem covered101 : Covered 101 := addRow covered100 count7 97

theorem covered102 : Covered 102 := addRow covered101 count313 37

theorem covered103 : Covered 103 := addRow covered102 count3 101

theorem covered104 : Covered 104 := addRow covered103 count127 73

theorem covered105 : Covered 105 := addRow covered104 count19 97

theorem covered106 : Covered 106 := addRow covered105 count149 71

theorem covered107 : Covered 107 := addRow covered106 count311 43

theorem covered108 : Covered 108 := addRow covered107 count227 59

theorem covered109 : Covered 109 := addRow covered108 count13 103

theorem covered110 : Covered 110 := addRow covered109 count127 79

theorem covered111 : Covered 111 := addRow covered110 count43 97

theorem covered112 : Covered 112 := addRow covered111 count47 97

theorem covered113 : Covered 113 := addRow covered112 count7 109

theorem covered114 : Covered 114 := addRow covered113 count389 37

theorem covered115 : Covered 115 := addRow covered114 count3 113

theorem covered116 : Covered 116 := addRow covered115 count41 103

theorem covered117 : Covered 117 := addRow covered116 count53 101

theorem covered118 : Covered 118 := addRow covered117 count197 73

theorem covered119 : Covered 119 := addRow covered118 count37 107

theorem covered120 : Covered 120 := addRow covered119 count31 109

theorem covered121 : Covered 121 := addRow covered120 count131 89

theorem covered122 : Covered 122 := addRow covered121 count47 107

theorem covered123 : Covered 123 := addRow covered122 count71 103

theorem covered124 : Covered 124 := addRow covered123 count31 113

theorem covered125 : Covered 125 := addRow covered124 count89 101

theorem covered126 : Covered 126 := addRow covered125 count41 113

theorem covered127 : Covered 127 := addRow covered126 count193 83

theorem covered128 : Covered 128 := addRow covered127 count97 103

theorem covered129 : Covered 129 := addRow covered128 count701 3

theorem covered130 : Covered 130 := addRow covered129 count83 107

theorem covered131 : Covered 131 := addRow covered130 count61 113

theorem covered132 : Covered 132 := addRow covered131 count277 73

theorem covered133 : Covered 133 := addRow covered132 count13 127

theorem covered134 : Covered 134 := addRow covered133 count17 127

theorem covered135 : Covered 135 := addRow covered134 count107 107

theorem covered136 : Covered 136 := addRow covered135 count313 71

theorem covered137 : Covered 137 := addRow covered136 count13 131

theorem covered138 : Covered 138 := addRow covered137 count179 97

theorem covered139 : Covered 139 := addRow covered138 count3 137

theorem covered140 : Covered 140 := addRow covered139 count23 131

theorem covered141 : Covered 141 := addRow covered140 count7 137

theorem covered142 : Covered 142 := addRow covered141 count5 139

theorem covered143 : Covered 143 := addRow covered142 count173 103

theorem covered144 : Covered 144 := addRow covered143 count17 137

theorem covered145 : Covered 145 := addRow covered144 count43 131

theorem covered146 : Covered 146 := addRow covered145 count167 107

theorem covered147 : Covered 147 := addRow covered146 count409 67

theorem covered148 : Covered 148 := addRow covered147 count59 131

theorem covered149 : Covered 149 := addRow covered148 count37 137

theorem covered150 : Covered 150 := addRow covered149 count157 113

theorem covered151 : Covered 151 := addRow covered150 count163 113

theorem covered152 : Covered 152 := addRow covered151 count5 149

theorem covered153 : Covered 153 := addRow covered152 count3 151

theorem covered154 : Covered 154 := addRow covered153 count83 131

theorem covered155 : Covered 155 := addRow covered154 count89 131

theorem covered156 : Covered 156 := addRow covered155 count241 103

theorem covered157 : Covered 157 := addRow covered156 count61 139

theorem covered158 : Covered 158 := addRow covered157 count67 139

theorem covered159 : Covered 159 := addRow covered158 count673 37

theorem covered160 : Covered 160 := addRow covered159 count23 151

theorem covered161 : Covered 161 := addRow covered160 count619 47

theorem covered162 : Covered 162 := addRow covered161 count41 149

theorem covered163 : Covered 163 := addRow covered162 count281 103

theorem covered164 : Covered 164 := addRow covered163 count17 157

theorem covered165 : Covered 165 := addRow covered164 count139 131

theorem covered166 : Covered 166 := addRow covered165 count167 127

theorem covered167 : Covered 167 := addRow covered166 count251 113

theorem covered168 : Covered 168 := addRow covered167 count11 163

theorem covered169 : Covered 169 := addRow covered168 count71 149

theorem covered170 : Covered 170 := addRow covered169 count137 137

theorem covered171 : Covered 171 := addRow covered170 count7 167

theorem covered172 : Covered 172 := addRow covered171 count137 139

theorem covered173 : Covered 173 := addRow covered172 count577 67

theorem covered174 : Covered 174 := addRow covered173 count157 137

theorem covered175 : Covered 175 := addRow covered174 count37 163

theorem covered176 : Covered 176 := addRow covered175 count23 167

theorem covered177 : Covered 177 := addRow covered176 count43 163

theorem covered178 : Covered 178 := addRow covered177 count313 113

theorem covered179 : Covered 179 := addRow covered178 count223 131

theorem covered180 : Covered 180 := addRow covered179 count17 173

theorem covered181 : Covered 181 := addRow covered180 count593 73

theorem covered182 : Covered 182 := addRow covered181 count47 167

theorem covered183 : Covered 183 := addRow covered182 count53 167

theorem covered184 : Covered 184 := addRow covered183 count11 179

theorem covered185 : Covered 185 := addRow covered184 count647 67

theorem covered186 : Covered 186 := addRow covered185 count41 173

theorem covered187 : Covered 187 := addRow covered186 count113 157

theorem covered188 : Covered 188 := addRow covered187 count47 173

theorem covered189 : Covered 189 := addRow covered188 count19 181

theorem covered190 : Covered 190 := addRow covered189 count137 157

theorem covered191 : Covered 191 := addRow covered190 count107 163

theorem covered192 : Covered 192 := addRow covered191 count41 179

theorem covered193 : Covered 193 := addRow covered192 count113 163

theorem covered194 : Covered 194 := addRow covered193 count103 167

theorem covered195 : Covered 195 := addRow covered194 count107 167

theorem covered196 : Covered 196 := addRow covered195 count109 167

theorem covered197 : Covered 197 := addRow covered196 count7 193

theorem covered198 : Covered 198 := addRow covered197 count97 173

theorem covered199 : Covered 199 := addRow covered198 count3 197

theorem covered200 : Covered 200 := addRow covered199 count23 191

theorem covered201 : Covered 201 := addRow covered200 count29 191

theorem covered202 : Covered 202 := addRow covered201 count197 157

theorem covered203 : Covered 203 := addRow covered202 count7 199

theorem covered204 : Covered 204 := addRow covered203 count17 197

theorem covered205 : Covered 205 := addRow covered204 count89 181

theorem covered206 : Covered 206 := addRow covered205 count23 197

theorem covered207 : Covered 207 := addRow covered206 count107 179

theorem covered208 : Covered 208 := addRow covered207 count277 149

theorem covered209 : Covered 209 := addRow covered208 count281 149

theorem covered210 : Covered 210 := addRow covered209 count617 97

theorem covered211 : Covered 211 := addRow covered210 count113 181

theorem covered212 : Covered 212 := addRow covered211 count167 173

theorem covered213 : Covered 213 := addRow covered212 count3 211

theorem covered214 : Covered 214 := addRow covered213 count83 191

theorem covered215 : Covered 215 := addRow covered214 count181 173

theorem covered216 : Covered 216 := addRow covered215 count83 193

theorem covered217 : Covered 217 := addRow covered216 count397 139

theorem covered218 : Covered 218 := addRow covered217 count73 197

theorem covered219 : Covered 219 := addRow covered218 count71 199

theorem covered220 : Covered 220 := addRow covered219 count211 173

theorem covered221 : Covered 221 := addRow covered220 count89 197

theorem covered222 : Covered 222 := addRow covered221 count97 197

theorem covered223 : Covered 223 := addRow covered222 count263 167

theorem covered224 : Covered 224 := addRow covered223 count761 89

theorem covered225 : Covered 225 := addRow covered224 count337 157

theorem covered226 : Covered 226 := addRow covered225 count149 191

theorem covered227 : Covered 227 := addRow covered226 count457 139

theorem covered228 : Covered 228 := addRow covered227 count59 211

theorem covered229 : Covered 229 := addRow covered228 count151 193

theorem covered230 : Covered 230 := addRow covered229 count157 193

theorem covered231 : Covered 231 := addRow covered230 count173 191

theorem covered232 : Covered 232 := addRow covered231 count379 157

theorem covered233 : Covered 233 := addRow covered232 count251 179

theorem covered234 : Covered 234 := addRow covered233 count83 211

theorem covered235 : Covered 235 := addRow covered234 count151 199

theorem covered236 : Covered 236 := addRow covered235 count167 197

theorem covered237 : Covered 237 := addRow covered236 count311 173

theorem covered238 : Covered 238 := addRow covered237 count47 223

theorem covered239 : Covered 239 := addRow covered238 count53 223

theorem covered240 : Covered 240 := addRow covered239 count1063 61

theorem covered241 : Covered 241 := addRow covered240 count43 227

theorem covered242 : Covered 242 := addRow covered241 count41 229

theorem covered243 : Covered 243 := addRow covered242 count71 223

theorem covered244 : Covered 244 := addRow covered243 count47 229

theorem covered245 : Covered 245 := addRow covered244 count37 233

theorem covered246 : Covered 246 := addRow covered245 count41 233

theorem covered247 : Covered 247 := addRow covered246 count43 233

theorem covered248 : Covered 248 := addRow covered247 count227 199

theorem covered249 : Covered 249 := addRow covered248 count53 233

theorem covered250 : Covered 250 := addRow covered249 count31 239

theorem covered251 : Covered 251 := addRow covered250 count29 241

theorem covered252 : Covered 252 := addRow covered251 count241 199

theorem covered253 : Covered 253 := addRow covered252 count293 191

theorem covered254 : Covered 254 := addRow covered253 count47 239

theorem covered255 : Covered 255 := addRow covered254 count131 223

theorem covered256 : Covered 256 := addRow covered255 count487 163

theorem covered257 : Covered 257 := addRow covered256 count53 241

theorem covered258 : Covered 258 := addRow covered257 count127 227

theorem covered259 : Covered 259 := addRow covered258 count19 251

theorem covered260 : Covered 260 := addRow covered259 count23 251

theorem covered261 : Covered 261 := addRow covered260 count107 233

theorem covered262 : Covered 262 := addRow covered261 count347 193

theorem covered263 : Covered 263 := addRow covered262 count13 257

theorem covered264 : Covered 264 := addRow covered263 count17 257

theorem covered265 : Covered 265 := addRow covered264 count19 257

theorem covered266 : Covered 266 := addRow covered265 count599 157

theorem covered267 : Covered 267 := addRow covered266 count7 263

theorem covered268 : Covered 268 := addRow covered267 count11 263

theorem covered269 : Covered 269 := addRow covered268 count13 263

theorem covered270 : Covered 270 := addRow covered269 count109 241

theorem covered271 : Covered 271 := addRow covered270 count113 241

theorem covered272 : Covered 272 := addRow covered271 count5 269

theorem covered273 : Covered 273 := addRow covered272 count3 271

theorem covered274 : Covered 274 := addRow covered273 count5 271

theorem covered275 : Covered 275 := addRow covered274 count89 251

theorem covered276 : Covered 276 := addRow covered275 count17 269

theorem covered277 : Covered 277 := addRow covered276 count193 233

theorem covered278 : Covered 278 := addRow covered277 count103 251

theorem covered279 : Covered 279 := addRow covered278 count613 167

theorem covered280 : Covered 280 := addRow covered279 count23 271

theorem covered281 : Covered 281 := addRow covered280 count113 251

theorem covered282 : Covered 282 := addRow covered281 count97 257

theorem covered283 : Covered 283 := addRow covered282 count1049 107

theorem covered284 : Covered 284 := addRow covered283 count5 281

theorem covered285 : Covered 285 := addRow covered284 count3 283

theorem covered286 : Covered 286 := addRow covered285 count1303 73

theorem covered287 : Covered 287 := addRow covered286 count13 281

theorem covered288 : Covered 288 := addRow covered287 count11 283

theorem covered289 : Covered 289 := addRow covered288 count71 269

theorem covered290 : Covered 290 := addRow covered289 count467 199

theorem covered291 : Covered 291 := addRow covered290 count521 193

theorem covered292 : Covered 292 := addRow covered291 count73 271

theorem covered293 : Covered 293 := addRow covered292 count79 271

theorem covered294 : Covered 294 := addRow covered293 count83 271

theorem covered295 : Covered 295 := addRow covered294 count433 211

theorem covered296 : Covered 296 := addRow covered295 count67 277

theorem covered297 : Covered 297 := addRow covered296 count173 257

theorem covered298 : Covered 298 := addRow covered297 count59 281

theorem covered299 : Covered 299 := addRow covered298 count577 193

theorem covered300 : Covered 300 := addRow covered299 count547 199

theorem covered301 : Covered 301 := addRow covered300 count61 283

theorem covered302 : Covered 302 := addRow covered301 count67 283

theorem covered303 : Covered 303 := addRow covered302 count71 283

theorem covered304 : Covered 304 := addRow covered303 count83 281

theorem covered305 : Covered 305 := addRow covered304 count107 277

theorem covered306 : Covered 306 := addRow covered305 count157 269

theorem covered307 : Covered 307 := addRow covered306 count397 229

theorem covered308 : Covered 308 := addRow covered307 count47 293

theorem covered309 : Covered 309 := addRow covered308 count101 283

theorem covered310 : Covered 310 := addRow covered309 count823 167

theorem covered311 : Covered 311 := addRow covered310 count61 293

theorem covered312 : Covered 312 := addRow covered311 count149 277

theorem covered313 : Covered 313 := addRow covered312 count71 293

theorem covered314 : Covered 314 := addRow covered313 count127 283

theorem covered315 : Covered 315 := addRow covered314 count163 277

theorem covered316 : Covered 316 := addRow covered315 count149 281

theorem covered317 : Covered 317 := addRow covered316 count383 241

theorem covered318 : Covered 318 := addRow covered317 count227 269

theorem covered319 : Covered 319 := addRow covered318 count37 307

theorem covered320 : Covered 320 := addRow covered319 count157 283

theorem covered321 : Covered 321 := addRow covered320 count29 311

theorem covered322 : Covered 322 := addRow covered321 count47 307

theorem covered323 : Covered 323 := addRow covered322 count199 277

theorem covered324 : Covered 324 := addRow covered323 count31 313

theorem covered325 : Covered 325 := addRow covered324 count37 313

theorem covered326 : Covered 326 := addRow covered325 count23 317

theorem covered327 : Covered 327 := addRow covered326 count53 311

theorem covered328 : Covered 328 := addRow covered327 count269 271

theorem covered329 : Covered 329 := addRow covered328 count37 317

theorem covered330 : Covered 330 := addRow covered329 count211 283

theorem covered331 : Covered 331 := addRow covered330 count463 241

theorem covered332 : Covered 332 := addRow covered331 count47 317

theorem covered333 : Covered 333 := addRow covered332 count71 313

theorem covered334 : Covered 334 := addRow covered333 count103 307

theorem covered335 : Covered 335 := addRow covered334 count1213 137

theorem covered336 : Covered 336 := addRow covered335 count67 317

theorem covered337 : Covered 337 := addRow covered336 count13 331

theorem covered338 : Covered 338 := addRow covered337 count97 313

theorem covered339 : Covered 339 := addRow covered338 count3 337

theorem covered340 : Covered 340 := addRow covered339 count23 331

theorem covered341 : Covered 341 := addRow covered340 count7 337

theorem covered342 : Covered 342 := addRow covered341 count353 271

theorem covered343 : Covered 343 := addRow covered342 count13 337

theorem covered344 : Covered 344 := addRow covered343 count17 337

theorem covered345 : Covered 345 := addRow covered344 count373 271

theorem covered346 : Covered 346 := addRow covered345 count109 317

theorem covered347 : Covered 347 := addRow covered346 count53 331

theorem covered348 : Covered 348 := addRow covered347 count313 283

theorem covered349 : Covered 349 := addRow covered348 count3 347

theorem covered350 : Covered 350 := addRow covered349 count367 277

theorem covered351 : Covered 351 := addRow covered350 count7 347

theorem covered352 : Covered 352 := addRow covered351 count5 349

theorem covered353 : Covered 353 := addRow covered352 count79 331

theorem covered354 : Covered 354 := addRow covered353 count17 347

theorem covered355 : Covered 355 := addRow covered354 count181 313

theorem covered356 : Covered 356 := addRow covered355 count167 317

theorem covered357 : Covered 357 := addRow covered356 count229 307

theorem covered358 : Covered 358 := addRow covered357 count11 353

theorem covered359 : Covered 359 := addRow covered358 count37 347

theorem covered360 : Covered 360 := addRow covered359 count109 331

theorem covered361 : Covered 361 := addRow covered360 count89 337

theorem covered362 : Covered 362 := addRow covered361 count5 359

theorem covered363 : Covered 363 := addRow covered362 count613 251

theorem covered364 : Covered 364 := addRow covered363 count31 353

theorem covered365 : Covered 365 := addRow covered364 count223 317

theorem covered366 : Covered 366 := addRow covered365 count431 283

theorem covered367 : Covered 367 := addRow covered366 count61 349

theorem covered368 : Covered 368 := addRow covered367 count509 271

theorem covered369 : Covered 369 := addRow covered368 count79 347

theorem covered370 : Covered 370 := addRow covered369 count83 347

theorem covered371 : Covered 371 := addRow covered370 count139 337

theorem covered372 : Covered 372 := addRow covered371 count257 317

theorem covered373 : Covered 373 := addRow covered372 count317 307

theorem covered374 : Covered 374 := addRow covered373 count17 367

theorem covered375 : Covered 375 := addRow covered374 count337 307

theorem covered376 : Covered 376 := addRow covered375 count313 311

theorem covered377 : Covered 377 := addRow covered376 count311 313

theorem covered378 : Covered 378 := addRow covered377 count11 373

theorem covered379 : Covered 379 := addRow covered378 count71 359

theorem covered380 : Covered 380 := addRow covered379 count127 349

theorem covered381 : Covered 381 := addRow covered380 count43 367

theorem covered382 : Covered 382 := addRow covered381 count5 379

theorem covered383 : Covered 383 := addRow covered382 count199 337

theorem covered384 : Covered 384 := addRow covered383 count59 367

theorem covered385 : Covered 385 := addRow covered384 count37 373

theorem covered386 : Covered 386 := addRow covered385 count67 367

theorem covered387 : Covered 387 := addRow covered386 count229 337

theorem covered388 : Covered 388 := addRow covered387 count73 367

theorem covered389 : Covered 389 := addRow covered388 count53 373

theorem covered390 : Covered 390 := addRow covered389 count31 379

theorem covered391 : Covered 391 := addRow covered390 count61 373

theorem covered392 : Covered 392 := addRow covered391 count67 373

theorem covered393 : Covered 393 := addRow covered392 count293 331

theorem covered394 : Covered 394 := addRow covered393 count47 379

theorem covered395 : Covered 395 := addRow covered394 count397 317

theorem covered396 : Covered 396 := addRow covered395 count109 367

theorem covered397 : Covered 397 := addRow covered396 count43 383

theorem covered398 : Covered 398 := addRow covered397 count47 383

theorem covered399 : Covered 399 := addRow covered398 count443 313

theorem covered400 : Covered 400 := addRow covered399 count103 373

theorem covered401 : Covered 401 := addRow covered400 count37 389

theorem covered402 : Covered 402 := addRow covered401 count41 389

theorem covered403 : Covered 403 := addRow covered402 count13 397

theorem covered404 : Covered 404 := addRow covered403 count97 379

theorem covered405 : Covered 405 := addRow covered404 count373 331

theorem covered406 : Covered 406 := addRow covered405 count277 347

theorem covered407 : Covered 407 := addRow covered406 count29 397

theorem covered408 : Covered 408 := addRow covered407 count277 349

theorem covered409 : Covered 409 := addRow covered408 count37 397

theorem covered410 : Covered 410 := addRow covered409 count367 337

theorem covered411 : Covered 411 := addRow covered410 count29 401

theorem covered412 : Covered 412 := addRow covered411 count167 373

theorem covered413 : Covered 413 := addRow covered412 count113 383

theorem covered414 : Covered 414 := addRow covered413 count919 257

theorem covered415 : Covered 415 := addRow covered414 count317 349

theorem covered416 : Covered 416 := addRow covered415 count17 409

theorem covered417 : Covered 417 := addRow covered416 count107 389

theorem covered418 : Covered 418 := addRow covered417 count313 353

theorem covered419 : Covered 419 := addRow covered418 count79 397

theorem covered420 : Covered 420 := addRow covered419 count31 409

theorem covered421 : Covered 421 := addRow covered420 count223 373

theorem covered422 : Covered 422 := addRow covered421 count97 397

theorem covered423 : Covered 423 := addRow covered422 count7 419

theorem covered424 : Covered 424 := addRow covered423 count5 421

theorem covered425 : Covered 425 := addRow covered424 count151 389

theorem covered426 : Covered 426 := addRow covered425 count191 383

theorem covered427 : Covered 427 := addRow covered426 count13 421

theorem covered428 : Covered 428 := addRow covered427 count67 409

theorem covered429 : Covered 429 := addRow covered428 count19 421

theorem covered430 : Covered 430 := addRow covered429 count617 317

theorem covered431 : Covered 431 := addRow covered430 count139 397

theorem covered432 : Covered 432 := addRow covered431 count277 373

theorem covered433 : Covered 433 := addRow covered432 count3 431

theorem covered434 : Covered 434 := addRow covered433 count1279 227

theorem covered435 : Covered 435 := addRow covered434 count139 401

theorem covered436 : Covered 436 := addRow covered435 count241 383

theorem covered437 : Covered 437 := addRow covered436 count7 433

theorem covered438 : Covered 438 := addRow covered437 count947 277

theorem covered439 : Covered 439 := addRow covered438 count673 317

theorem covered440 : Covered 440 := addRow covered439 count127 409

theorem covered441 : Covered 441 := addRow covered440 count131 409

theorem covered442 : Covered 442 := addRow covered441 count73 421

theorem covered443 : Covered 443 := addRow covered442 count199 397

theorem covered444 : Covered 444 := addRow covered443 count283 383

theorem covered445 : Covered 445 := addRow covered444 count293 383

theorem covered446 : Covered 446 := addRow covered445 count157 409

theorem covered447 : Covered 447 := addRow covered446 count43 433

theorem covered448 : Covered 448 := addRow covered447 count277 389

theorem covered449 : Covered 449 := addRow covered448 count223 401

theorem covered450 : Covered 450 := addRow covered449 count331 383

theorem covered451 : Covered 451 := addRow covered450 count37 439

theorem covered452 : Covered 452 := addRow covered451 count137 419

theorem covered453 : Covered 453 := addRow covered452 count491 359

theorem covered454 : Covered 454 := addRow covered453 count269 397

theorem covered455 : Covered 455 := addRow covered454 count421 373

theorem covered456 : Covered 456 := addRow covered455 count41 443

theorem covered457 : Covered 457 := addRow covered456 count373 383

theorem covered458 : Covered 458 := addRow covered457 count401 379

theorem covered459 : Covered 459 := addRow covered458 count53 443

theorem covered460 : Covered 460 := addRow covered459 count103 433

theorem covered461 : Covered 461 := addRow covered460 count107 433

theorem covered462 : Covered 462 := addRow covered461 count241 409

theorem covered463 : Covered 463 := addRow covered462 count293 401

theorem covered464 : Covered 464 := addRow covered463 count47 449

theorem covered465 : Covered 465 := addRow covered464 count19 457

theorem covered466 : Covered 466 := addRow covered465 count313 401

theorem covered467 : Covered 467 := addRow covered466 count349 397

theorem covered468 : Covered 468 := addRow covered467 count97 443

theorem covered469 : Covered 469 := addRow covered468 count13 463

theorem covered470 : Covered 470 := addRow covered469 count23 461

theorem covered471 : Covered 471 := addRow covered470 count163 433

theorem covered472 : Covered 472 := addRow covered471 count523 373

theorem covered473 : Covered 473 := addRow covered472 count113 443

theorem covered474 : Covered 474 := addRow covered473 count17 467

theorem covered475 : Covered 475 := addRow covered474 count131 443

theorem covered476 : Covered 476 := addRow covered475 count157 439

theorem covered477 : Covered 477 := addRow covered476 count29 467

theorem covered478 : Covered 478 := addRow covered477 count277 419

theorem covered479 : Covered 479 := addRow covered478 count79 457

theorem covered480 : Covered 480 := addRow covered479 count83 457

theorem covered481 : Covered 481 := addRow covered480 count521 383

theorem covered482 : Covered 482 := addRow covered481 count5 479

theorem covered483 : Covered 483 := addRow covered482 count79 461

theorem covered484 : Covered 484 := addRow covered483 count73 463

theorem covered485 : Covered 485 := addRow covered484 count181 443

theorem covered486 : Covered 486 := addRow covered485 count17 479

theorem covered487 : Covered 487 := addRow covered486 count263 431

theorem covered488 : Covered 488 := addRow covered487 count73 467

theorem covered489 : Covered 489 := addRow covered488 count263 433

theorem covered490 : Covered 490 := addRow covered489 count103 463

theorem covered491 : Covered 491 := addRow covered490 count7 487

theorem covered492 : Covered 492 := addRow covered491 count277 433

theorem covered493 : Covered 493 := addRow covered492 count3 491

theorem covered494 : Covered 494 := addRow covered493 count5 491

theorem covered495 : Covered 495 := addRow covered494 count107 467

theorem covered496 : Covered 496 := addRow covered495 count167 457

theorem covered497 : Covered 497 := addRow covered496 count61 479

theorem covered498 : Covered 498 := addRow covered497 count227 449

theorem covered499 : Covered 499 := addRow covered498 count163 461

theorem covered500 : Covered 500 := addRow covered499 count661 379

theorem covered501 : Covered 501 := addRow covered500 count163 463

theorem covered502 : Covered 502 := addRow covered501 count307 439

theorem covered503 : Covered 503 := addRow covered502 count53 487

theorem covered504 : Covered 504 := addRow covered503 count157 467

theorem covered505 : Covered 505 := addRow covered504 count181 463

theorem covered506 : Covered 506 := addRow covered505 count331 439

theorem covered507 : Covered 507 := addRow covered506 count443 421

theorem covered508 : Covered 508 := addRow covered507 count313 443

theorem covered509 : Covered 509 := addRow covered508 count79 487

theorem covered510 : Covered 510 := addRow covered509 count467 419

theorem covered511 : Covered 511 := addRow covered510 count37 499

theorem covered512 : Covered 512 := addRow covered511 count41 499

theorem covered513 : Covered 513 := addRow covered512 count199 467

theorem covered514 : Covered 514 := addRow covered513 count83 491

theorem covered515 : Covered 515 := addRow covered514 count37 503

theorem covered516 : Covered 516 := addRow covered515 count109 487

theorem covered517 : Covered 517 := addRow covered516 count229 467

theorem covered518 : Covered 518 := addRow covered517 count67 499

theorem covered519 : Covered 519 := addRow covered518 count53 503

theorem covered520 : Covered 520 := addRow covered519 count31 509

theorem covered521 : Covered 521 := addRow covered520 count139 487

theorem covered522 : Covered 522 := addRow covered521 count313 457

theorem covered523 : Covered 523 := addRow covered522 count71 503

theorem covered524 : Covered 524 := addRow covered523 count47 509

theorem covered525 : Covered 525 := addRow covered524 count163 487

theorem covered526 : Covered 526 := addRow covered525 count307 463

theorem covered527 : Covered 527 := addRow covered526 count457 439

theorem covered528 : Covered 528 := addRow covered527 count179 487

theorem covered529 : Covered 529 := addRow covered528 count13 523

theorem covered530 : Covered 530 := addRow covered529 count17 523

theorem covered531 : Covered 531 := addRow covered530 count757 397

theorem covered532 : Covered 532 := addRow covered531 count313 467

theorem covered533 : Covered 533 := addRow covered532 count491 439

theorem covered534 : Covered 534 := addRow covered533 count467 443

theorem covered535 : Covered 535 := addRow covered534 count151 499

theorem covered536 : Covered 536 := addRow covered535 count227 487

theorem covered537 : Covered 537 := addRow covered536 count43 523

theorem covered538 : Covered 538 := addRow covered537 count167 499

theorem covered539 : Covered 539 := addRow covered538 count223 491

theorem covered540 : Covered 540 := addRow covered539 count991 373

theorem covered541 : Covered 541 := addRow covered540 count163 503

theorem covered542 : Covered 542 := addRow covered541 count401 463

theorem covered543 : Covered 543 := addRow covered542 count173 503

theorem covered544 : Covered 544 := addRow covered543 count73 523

theorem covered545 : Covered 545 := addRow covered544 count397 467

theorem covered546 : Covered 546 := addRow covered545 count157 509

theorem covered547 : Covered 547 := addRow covered546 count193 503

theorem covered548 : Covered 548 := addRow covered547 count103 521

theorem covered549 : Covered 549 := addRow covered548 count101 523

theorem covered550 : Covered 550 := addRow covered549 count103 523

theorem covered551 : Covered 551 := addRow covered550 count733 421

theorem covered552 : Covered 552 := addRow covered551 count617 439

theorem covered553 : Covered 553 := addRow covered552 count443 467

theorem covered554 : Covered 554 := addRow covered553 count127 523

theorem covered555 : Covered 555 := addRow covered554 count19 547

theorem covered556 : Covered 556 := addRow covered555 count677 433

theorem covered557 : Covered 557 := addRow covered556 count271 499

theorem covered558 : Covered 558 := addRow covered557 count467 467

theorem covered559 : Covered 559 := addRow covered558 count281 499

theorem covered560 : Covered 560 := addRow covered559 count607 449

theorem covered561 : Covered 561 := addRow covered560 count173 521

theorem covered562 : Covered 562 := addRow covered561 count277 503

theorem covered563 : Covered 563 := addRow covered562 count173 523

theorem covered564 : Covered 564 := addRow covered563 count17 557

theorem covered565 : Covered 565 := addRow covered564 count3 563

theorem covered566 : Covered 566 := addRow covered565 count191 523

theorem covered567 : Covered 567 := addRow covered566 count271 509

theorem covered568 : Covered 568 := addRow covered567 count11 563

theorem covered569 : Covered 569 := addRow covered568 count79 547

theorem covered570 : Covered 570 := addRow covered569 count109 541

theorem covered571 : Covered 571 := addRow covered570 count223 523

theorem covered572 : Covered 572 := addRow covered571 count5 569

theorem covered573 : Covered 573 := addRow covered572 count3 571

theorem covered574 : Covered 574 := addRow covered573 count103 547

theorem covered575 : Covered 575 := addRow covered574 count743 443

theorem covered576 : Covered 576 := addRow covered575 count67 557

theorem covered577 : Covered 577 := addRow covered576 count397 499

theorem covered578 : Covered 578 := addRow covered577 count257 523

theorem covered579 : Covered 579 := addRow covered578 count163 541

theorem covered580 : Covered 580 := addRow covered579 count617 467

theorem covered581 : Covered 581 := addRow covered580 count61 563

theorem covered582 : Covered 582 := addRow covered581 count149 547

theorem covered583 : Covered 583 := addRow covered582 count503 487

theorem covered584 : Covered 584 := addRow covered583 count157 547

theorem covered585 : Covered 585 := addRow covered584 count19 577

theorem covered586 : Covered 586 := addRow covered585 count109 557

theorem covered587 : Covered 587 := addRow covered586 count53 571

theorem covered588 : Covered 588 := addRow covered587 count401 509

theorem covered589 : Covered 589 := addRow covered588 count719 461

theorem covered590 : Covered 590 := addRow covered589 count103 563

theorem covered591 : Covered 591 := addRow covered590 count139 557

theorem covered592 : Covered 592 := addRow covered591 count47 577

theorem covered593 : Covered 593 := addRow covered592 count79 571

theorem covered594 : Covered 594 := addRow covered593 count97 569

theorem covered595 : Covered 595 := addRow covered594 count3 593

theorem covered596 : Covered 596 := addRow covered595 count67 577

theorem covered597 : Covered 597 := addRow covered596 count107 569

theorem covered598 : Covered 598 := addRow covered597 count73 577

theorem covered599 : Covered 599 := addRow covered598 count37 587

theorem covered600 : Covered 600 := addRow covered599 count127 569

theorem covered601 : Covered 601 := addRow covered600 count89 577

theorem covered602 : Covered 602 := addRow covered601 count677 479

theorem covered603 : Covered 603 := addRow covered602 count199 557

theorem covered604 : Covered 604 := addRow covered603 count31 593

theorem covered605 : Covered 605 := addRow covered604 count139 571

theorem covered606 : Covered 606 := addRow covered605 count587 499

theorem covered607 : Covered 607 := addRow covered606 count193 563

theorem covered608 : Covered 608 := addRow covered607 count127 577

theorem covered609 : Covered 609 := addRow covered608 count79 587

theorem covered610 : Covered 610 := addRow covered609 count23 601

theorem covered611 : Covered 611 := addRow covered610 count89 587

theorem covered612 : Covered 612 := addRow covered611 count907 457

theorem covered613 : Covered 613 := addRow covered612 count317 547

theorem covered614 : Covered 614 := addRow covered613 count17 607

theorem covered615 : Covered 615 := addRow covered614 count19 607

theorem covered616 : Covered 616 := addRow covered615 count83 593

theorem covered617 : Covered 617 := addRow covered616 count199 571

theorem covered618 : Covered 618 := addRow covered617 count11 613

theorem covered619 : Covered 619 := addRow covered618 count13 613

theorem covered620 : Covered 620 := addRow covered619 count103 593

theorem covered621 : Covered 621 := addRow covered620 count7 617

theorem covered622 : Covered 622 := addRow covered621 count5 619

theorem covered623 : Covered 623 := addRow covered622 count7 619

theorem covered624 : Covered 624 := addRow covered623 count31 613

theorem covered625 : Covered 625 := addRow covered624 count37 613

theorem covered626 : Covered 626 := addRow covered625 count347 557

theorem covered627 : Covered 627 := addRow covered626 count647 509

theorem covered628 : Covered 628 := addRow covered627 count103 601

theorem covered629 : Covered 629 := addRow covered628 count53 613

theorem covered630 : Covered 630 := addRow covered629 count31 619

theorem covered631 : Covered 631 := addRow covered630 count89 607

theorem covered632 : Covered 632 := addRow covered631 count97 607

theorem covered633 : Covered 633 := addRow covered632 count293 571

theorem covered634 : Covered 634 := addRow covered633 count47 619

theorem covered635 : Covered 635 := addRow covered634 count107 607

theorem covered636 : Covered 636 := addRow covered635 count83 613

theorem covered637 : Covered 637 := addRow covered636 count13 631

theorem covered638 : Covered 638 := addRow covered637 count97 613

theorem covered639 : Covered 639 := addRow covered638 count19 631

theorem covered640 : Covered 640 := addRow covered639 count811 499

theorem covered641 : Covered 641 := addRow covered640 count139 607

theorem covered642 : Covered 642 := addRow covered641 count97 617

theorem covered643 : Covered 643 := addRow covered642 count3 641

theorem covered644 : Covered 644 := addRow covered643 count509 547

theorem covered645 : Covered 645 := addRow covered644 count163 607

theorem covered646 : Covered 646 := addRow covered645 count277 587

theorem covered647 : Covered 647 := addRow covered646 count7 643

theorem covered648 : Covered 648 := addRow covered647 count257 593

theorem covered649 : Covered 649 := addRow covered648 count3 647

theorem covered650 : Covered 650 := addRow covered649 count127 619

theorem covered651 : Covered 651 := addRow covered650 count139 617

theorem covered652 : Covered 652 := addRow covered651 count23 643

theorem covered653 : Covered 653 := addRow covered652 count79 631

theorem covered654 : Covered 654 := addRow covered653 count83 631

theorem covered655 : Covered 655 := addRow covered654 count19 647

theorem covered656 : Covered 656 := addRow covered655 count347 587

theorem covered657 : Covered 657 := addRow covered656 count29 647

theorem covered658 : Covered 658 := addRow covered657 count607 547

theorem covered659 : Covered 659 := addRow covered658 count13 653

theorem covered660 : Covered 660 := addRow covered659 count563 557

theorem covered661 : Covered 661 := addRow covered660 count61 643

theorem covered662 : Covered 662 := addRow covered661 count23 653

theorem covered663 : Covered 663 := addRow covered662 count7 659

theorem covered664 : Covered 664 := addRow covered663 count5 661

theorem covered665 : Covered 665 := addRow covered664 count139 631

theorem covered666 : Covered 666 := addRow covered665 count17 659

theorem covered667 : Covered 667 := addRow covered666 count43 653

theorem covered668 : Covered 668 := addRow covered667 count233 617

theorem covered669 : Covered 669 := addRow covered668 count163 631

theorem covered670 : Covered 670 := addRow covered669 count103 643

theorem covered671 : Covered 671 := addRow covered670 count37 659

theorem covered672 : Covered 672 := addRow covered671 count2857 257

theorem covered673 : Covered 673 := addRow covered672 count113 643

theorem covered674 : Covered 674 := addRow covered673 count127 643

theorem covered675 : Covered 675 := addRow covered674 count3 673

theorem covered676 : Covered 676 := addRow covered675 count109 647

theorem covered677 : Covered 677 := addRow covered676 count53 661

theorem covered678 : Covered 678 := addRow covered677 count277 619

theorem covered679 : Covered 679 := addRow covered678 count151 643

theorem covered680 : Covered 680 := addRow covered679 count103 653

theorem covered681 : Covered 681 := addRow covered680 count809 541

theorem covered682 : Covered 682 := addRow covered681 count23 673

theorem covered683 : Covered 683 := addRow covered682 count311 619

theorem covered684 : Covered 684 := addRow covered683 count17 677

theorem covered685 : Covered 685 := addRow covered684 count19 677

theorem covered686 : Covered 686 := addRow covered685 count41 673

theorem covered687 : Covered 687 := addRow covered686 count457 599

theorem covered688 : Covered 688 := addRow covered687 count11 683

theorem covered689 : Covered 689 := addRow covered688 count13 683

theorem covered690 : Covered 690 := addRow covered689 count109 661

theorem covered691 : Covered 691 := addRow covered690 count373 617

theorem covered692 : Covered 692 := addRow covered691 count487 599

theorem covered693 : Covered 693 := addRow covered692 count3 691

theorem covered694 : Covered 694 := addRow covered693 count5 691

theorem covered695 : Covered 695 := addRow covered694 count593 587

theorem covered696 : Covered 696 := addRow covered695 count83 673

theorem covered697 : Covered 697 := addRow covered696 count13 691

theorem covered698 : Covered 698 := addRow covered697 count97 673

theorem covered699 : Covered 699 := addRow covered698 count19 691

theorem covered700 : Covered 700 := addRow covered699 count23 691

theorem covered701 : Covered 701 := addRow covered700 count107 673

theorem covered702 : Covered 702 := addRow covered701 count191 659

theorem covered703 : Covered 703 := addRow covered702 count3 701

theorem covered704 : Covered 704 := addRow covered703 count73 683

theorem covered705 : Covered 705 := addRow covered704 count577 599

theorem covered706 : Covered 706 := addRow covered705 count487 613

theorem covered707 : Covered 707 := addRow covered706 count13 701

theorem covered708 : Covered 708 := addRow covered707 count97 683

theorem covered709 : Covered 709 := addRow covered708 count593 601

theorem covered710 : Covered 710 := addRow covered709 count467 619

theorem covered711 : Covered 711 := addRow covered710 count349 641

theorem covered712 : Covered 712 := addRow covered711 count5 709

theorem covered713 : Covered 713 := addRow covered712 count79 691

theorem covered714 : Covered 714 := addRow covered713 count587 607

theorem covered715 : Covered 715 := addRow covered714 count89 691

theorem covered716 : Covered 716 := addRow covered715 count191 673

theorem covered717 : Covered 717 := addRow covered716 count173 677

theorem covered718 : Covered 718 := addRow covered717 count103 691

theorem covered719 : Covered 719 := addRow covered718 count911 563

theorem covered720 : Covered 720 := addRow covered719 count563 617

theorem covered721 : Covered 721 := addRow covered720 count37 709

theorem covered722 : Covered 722 := addRow covered721 count167 683

theorem covered723 : Covered 723 := addRow covered722 count79 701

theorem covered724 : Covered 724 := addRow covered723 count47 709

theorem covered725 : Covered 725 := addRow covered724 count181 683

theorem covered726 : Covered 726 := addRow covered725 count227 677

theorem covered727 : Covered 727 := addRow covered726 count61 709

theorem covered728 : Covered 728 := addRow covered727 count233 677

theorem covered729 : Covered 729 := addRow covered728 count71 709

theorem covered730 : Covered 730 := addRow covered729 count523 631

theorem covered731 : Covered 731 := addRow covered730 count37 719

theorem covered732 : Covered 732 := addRow covered731 count227 683

theorem covered733 : Covered 733 := addRow covered732 count479 641

theorem covered734 : Covered 734 := addRow covered733 count467 643

theorem covered735 : Covered 735 := addRow covered734 count19 727

theorem covered736 : Covered 736 := addRow covered735 count149 701

theorem covered737 : Covered 737 := addRow covered736 count29 727

theorem covered738 : Covered 738 := addRow covered737 count1087 557

theorem covered739 : Covered 739 := addRow covered738 count13 733

theorem covered740 : Covered 740 := addRow covered739 count811 599

theorem covered741 : Covered 741 := addRow covered740 count43 727

theorem covered742 : Covered 742 := addRow covered741 count23 733

theorem covered743 : Covered 743 := addRow covered742 count7 739

theorem covered744 : Covered 744 := addRow covered743 count467 653

theorem covered745 : Covered 745 := addRow covered744 count3 743

theorem covered746 : Covered 746 := addRow covered745 count17 739

theorem covered747 : Covered 747 := addRow covered746 count733 617

theorem covered748 : Covered 748 := addRow covered747 count47 733

theorem covered749 : Covered 749 := addRow covered748 count13 743

theorem covered750 : Covered 750 := addRow covered749 count31 739

theorem covered751 : Covered 751 := addRow covered750 count61 733

theorem covered752 : Covered 752 := addRow covered751 count41 739

theorem covered753 : Covered 753 := addRow covered752 count541 653

theorem covered754 : Covered 754 := addRow covered753 count5 751

theorem covered755 : Covered 755 := addRow covered754 count37 743

theorem covered756 : Covered 756 := addRow covered755 count797 617

theorem covered757 : Covered 757 := addRow covered756 count373 683

theorem covered758 : Covered 758 := addRow covered757 count167 719

theorem covered759 : Covered 759 := addRow covered758 count19 751

theorem covered760 : Covered 760 := addRow covered759 count137 727

theorem covered761 : Covered 761 := addRow covered760 count29 751

theorem covered762 : Covered 762 := addRow covered761 count191 719

theorem covered763 : Covered 763 := addRow covered762 count13 757

theorem covered764 : Covered 764 := addRow covered763 count563 661

theorem covered765 : Covered 765 := addRow covered764 count43 751

theorem covered766 : Covered 766 := addRow covered765 count23 757

theorem covered767 : Covered 767 := addRow covered766 count659 647

theorem covered768 : Covered 768 := addRow covered767 count631 653

theorem covered769 : Covered 769 := addRow covered768 count19 761

theorem covered770 : Covered 770 := addRow covered769 count967 607

theorem covered771 : Covered 771 := addRow covered770 count107 743

theorem covered772 : Covered 772 := addRow covered771 count419 691

theorem covered773 : Covered 773 := addRow covered772 count503 677

theorem covered774 : Covered 774 := addRow covered773 count11 769

theorem covered775 : Covered 775 := addRow covered774 count433 691

theorem covered776 : Covered 776 := addRow covered775 count157 739

theorem covered777 : Covered 777 := addRow covered776 count7 773

theorem covered778 : Covered 778 := addRow covered777 count197 733

theorem covered779 : Covered 779 := addRow covered778 count281 719

theorem covered780 : Covered 780 := addRow covered779 count1237 577

theorem covered781 : Covered 781 := addRow covered780 count113 751

theorem covered782 : Covered 782 := addRow covered781 count167 743

theorem covered783 : Covered 783 := addRow covered782 count263 727

theorem covered784 : Covered 784 := addRow covered783 count691 659

theorem covered785 : Covered 785 := addRow covered784 count89 761

theorem covered786 : Covered 786 := addRow covered785 count191 743

theorem covered787 : Covered 787 := addRow covered786 count337 719

theorem covered788 : Covered 788 := addRow covered787 count103 761

theorem covered789 : Covered 789 := addRow covered788 count1811 509

theorem covered790 : Covered 790 := addRow covered789 count1093 607

theorem covered791 : Covered 791 := addRow covered790 count7 787

theorem covered792 : Covered 792 := addRow covered791 count179 751

theorem covered793 : Covered 793 := addRow covered792 count251 739

theorem covered794 : Covered 794 := addRow covered793 count661 673

theorem covered795 : Covered 795 := addRow covered794 count821 653

theorem covered796 : Covered 796 := addRow covered795 count149 761

theorem covered797 : Covered 797 := addRow covered796 count173 757

theorem covered798 : Covered 798 := addRow covered797 count257 743

theorem covered799 : Covered 799 := addRow covered798 count359 727

theorem covered800 : Covered 800 := addRow covered799 count127 769

theorem covered801 : Covered 801 := addRow covered800 count173 761

theorem covered802 : Covered 802 := addRow covered801 count2281 463

theorem covered803 : Covered 803 := addRow covered802 count113 773

theorem covered804 : Covered 804 := addRow covered803 count353 733

theorem covered805 : Covered 805 := addRow covered804 count131 773

theorem covered806 : Covered 806 := addRow covered805 count137 773

theorem covered807 : Covered 807 := addRow covered806 count457 719

theorem covered808 : Covered 808 := addRow covered807 count233 757

theorem covered809 : Covered 809 := addRow covered808 count743 677

theorem covered810 : Covered 810 := addRow covered809 count157 773

theorem covered811 : Covered 811 := addRow covered810 count229 761

theorem covered812 : Covered 812 := addRow covered811 count727 683

theorem covered813 : Covered 813 := addRow covered812 count53 797

theorem covered814 : Covered 814 := addRow covered813 count449 727

theorem covered815 : Covered 815 := addRow covered814 count421 733

theorem covered816 : Covered 816 := addRow covered815 count67 797

theorem covered817 : Covered 817 := addRow covered816 count1223 617

theorem covered818 : Covered 818 := addRow covered817 count283 757

theorem covered819 : Covered 819 := addRow covered818 count443 733

theorem covered820 : Covered 820 := addRow covered819 count991 653

theorem covered821 : Covered 821 := addRow covered820 count89 797

theorem covered822 : Covered 822 := addRow covered821 count41 809

theorem covered823 : Covered 823 := addRow covered822 count359 751

theorem covered824 : Covered 824 := addRow covered823 count631 709

theorem covered825 : Covered 825 := addRow covered824 count107 797

theorem covered826 : Covered 826 := addRow covered825 count379 751

theorem covered827 : Covered 827 := addRow covered826 count53 811

theorem covered828 : Covered 828 := addRow covered827 count353 757

theorem covered829 : Covered 829 := addRow covered828 count443 743

theorem covered830 : Covered 830 := addRow covered829 count137 797

theorem covered831 : Covered 831 := addRow covered830 count29 821

theorem covered832 : Covered 832 := addRow covered831 count523 733

theorem covered833 : Covered 833 := addRow covered832 count359 761

theorem covered834 : Covered 834 := addRow covered833 count283 773

theorem covered835 : Covered 835 := addRow covered834 count43 821

theorem covered836 : Covered 836 := addRow covered835 count23 827

theorem covered837 : Covered 837 := addRow covered836 count311 773

theorem covered838 : Covered 838 := addRow covered837 count313 773

theorem covered839 : Covered 839 := addRow covered838 count37 827

theorem covered840 : Covered 840 := addRow covered839 count859 691

theorem covered841 : Covered 841 := addRow covered840 count193 797

theorem covered842 : Covered 842 := addRow covered841 count347 773

theorem covered843 : Covered 843 := addRow covered842 count541 743

theorem covered844 : Covered 844 := addRow covered843 count11 839

theorem covered845 : Covered 845 := addRow covered844 count89 821

theorem covered846 : Covered 846 := addRow covered845 count563 743

theorem covered847 : Covered 847 := addRow covered846 count659 727

theorem covered848 : Covered 848 := addRow covered847 count67 829

theorem covered849 : Covered 849 := addRow covered848 count383 773

theorem covered850 : Covered 850 := addRow covered849 count83 827

theorem covered851 : Covered 851 := addRow covered850 count107 823

theorem covered852 : Covered 852 := addRow covered851 count179 811

theorem covered853 : Covered 853 := addRow covered852 count953 691

theorem covered854 : Covered 854 := addRow covered853 count47 839

theorem covered855 : Covered 855 := addRow covered854 count101 829

theorem covered856 : Covered 856 := addRow covered855 count677 733

theorem covered857 : Covered 857 := addRow covered856 count647 739

theorem covered858 : Covered 858 := addRow covered857 count11 853

theorem covered859 : Covered 859 := addRow covered858 count71 839

theorem covered860 : Covered 860 := addRow covered859 count367 787

theorem covered861 : Covered 861 := addRow covered860 count7 857

theorem covered862 : Covered 862 := addRow covered861 count5 859

theorem covered863 : Covered 863 := addRow covered862 count577 757

theorem covered864 : Covered 864 := addRow covered863 count389 787

theorem covered865 : Covered 865 := addRow covered864 count163 827

theorem covered866 : Covered 866 := addRow covered865 count677 743

theorem covered867 : Covered 867 := addRow covered866 count29 857

theorem covered868 : Covered 868 := addRow covered867 count277 809

theorem covered869 : Covered 869 := addRow covered868 count359 797

theorem covered870 : Covered 870 := addRow covered869 count773 733

theorem covered871 : Covered 871 := addRow covered870 count37 859

theorem covered872 : Covered 872 := addRow covered871 count23 863

theorem covered873 : Covered 873 := addRow covered872 count53 857

theorem covered874 : Covered 874 := addRow covered873 count233 823

theorem covered875 : Covered 875 := addRow covered874 count151 839

theorem covered876 : Covered 876 := addRow covered875 count41 863

theorem covered877 : Covered 877 := addRow covered876 count229 827

theorem covered878 : Covered 878 := addRow covered877 count47 863

theorem covered879 : Covered 879 := addRow covered878 count71 859

theorem covered880 : Covered 880 := addRow covered879 count487 787

theorem covered881 : Covered 881 := addRow covered880 count659 761

theorem covered882 : Covered 882 := addRow covered881 count67 863

theorem covered883 : Covered 883 := addRow covered882 count71 863

theorem covered884 : Covered 884 := addRow covered883 count5 881

theorem covered885 : Covered 885 := addRow covered884 count3 883

theorem covered886 : Covered 886 := addRow covered885 count137 853

theorem covered887 : Covered 887 := addRow covered886 count271 829

theorem covered888 : Covered 888 := addRow covered887 count283 827

theorem covered889 : Covered 889 := addRow covered888 count13 883

theorem covered890 : Covered 890 := addRow covered889 count23 881

theorem covered891 : Covered 891 := addRow covered890 count29 881

theorem covered892 : Covered 892 := addRow covered891 count677 769

theorem covered893 : Covered 893 := addRow covered892 count53 877

theorem covered894 : Covered 894 := addRow covered893 count17 887

theorem covered895 : Covered 895 := addRow covered894 count373 821

theorem covered896 : Covered 896 := addRow covered895 count23 887

theorem covered897 : Covered 897 := addRow covered896 count53 881

theorem covered898 : Covered 898 := addRow covered897 count47 883

theorem covered899 : Covered 899 := addRow covered898 count281 839

theorem covered900 : Covered 900 := addRow covered899 count367 827

theorem covered901 : Covered 901 := addRow covered900 count43 887

theorem covered902 : Covered 902 := addRow covered901 count47 887

theorem covered903 : Covered 903 := addRow covered902 count199 857

theorem covered904 : Covered 904 := addRow covered903 count197 859

theorem covered905 : Covered 905 := addRow covered904 count317 839

theorem covered906 : Covered 906 := addRow covered905 count227 857

theorem covered907 : Covered 907 := addRow covered906 count113 877

theorem covered908 : Covered 908 := addRow covered907 count227 859

theorem covered909 : Covered 909 := addRow covered908 count3 907

theorem covered910 : Covered 910 := addRow covered909 count109 881

theorem covered911 : Covered 911 := addRow covered910 count107 883

theorem covered912 : Covered 912 := addRow covered911 count241 859

theorem covered913 : Covered 913 := addRow covered912 count251 859

theorem covered914 : Covered 914 := addRow covered913 count103 887

theorem covered915 : Covered 915 := addRow covered914 count163 877

theorem covered916 : Covered 916 := addRow covered915 count23 907

theorem covered917 : Covered 917 := addRow covered916 count113 887

theorem covered918 : Covered 918 := addRow covered917 count179 877

theorem covered919 : Covered 919 := addRow covered918 count19 911

theorem covered920 : Covered 920 := addRow covered919 count23 911

theorem covered921 : Covered 921 := addRow covered920 count1231 719

theorem covered922 : Covered 922 := addRow covered921 count1063 743

theorem covered923 : Covered 923 := addRow covered922 count173 883

theorem covered924 : Covered 924 := addRow covered923 count11 919

theorem covered925 : Covered 925 := addRow covered924 count223 877

theorem covered926 : Covered 926 := addRow covered925 count523 827

theorem covered927 : Covered 927 := addRow covered926 count521 829

theorem covered928 : Covered 928 := addRow covered927 count233 877

theorem covered929 : Covered 929 := addRow covered928 count317 863

theorem covered930 : Covered 930 := addRow covered929 count83 907

theorem covered931 : Covered 931 := addRow covered930 count229 881

theorem covered932 : Covered 932 := addRow covered931 count5 929

theorem covered933 : Covered 933 := addRow covered932 count79 911

theorem covered934 : Covered 934 := addRow covered933 count587 827

theorem covered935 : Covered 935 := addRow covered934 count89 911

theorem covered936 : Covered 936 := addRow covered935 count241 883

theorem covered937 : Covered 937 := addRow covered936 count397 859

theorem covered938 : Covered 938 := addRow covered937 count233 887

theorem covered939 : Covered 939 := addRow covered938 count71 919

theorem covered940 : Covered 940 := addRow covered939 count547 839

theorem covered941 : Covered 941 := addRow covered940 count271 883

theorem covered942 : Covered 942 := addRow covered941 count149 907

theorem covered943 : Covered 943 := addRow covered942 count317 877

theorem covered944 : Covered 944 := addRow covered943 count269 887

theorem covered945 : Covered 945 := addRow covered944 count293 883

theorem covered946 : Covered 946 := addRow covered945 count313 881

theorem covered947 : Covered 947 := addRow covered946 count61 929

theorem covered948 : Covered 948 := addRow covered947 count179 907

theorem covered949 : Covered 949 := addRow covered948 count71 929

theorem covered950 : Covered 950 := addRow covered949 count307 887

theorem covered951 : Covered 951 := addRow covered950 count173 911

theorem covered952 : Covered 952 := addRow covered951 count137 919

theorem covered953 : Covered 953 := addRow covered952 count53 937

theorem covered954 : Covered 954 := addRow covered953 count1823 673

theorem covered955 : Covered 955 := addRow covered954 count223 907

theorem covered956 : Covered 956 := addRow covered955 count487 863

theorem covered957 : Covered 957 := addRow covered956 count199 911

theorem covered958 : Covered 958 := addRow covered957 count59 941

theorem covered959 : Covered 959 := addRow covered958 count557 857

theorem covered960 : Covered 960 := addRow covered959 count127 929

theorem covered961 : Covered 961 := addRow covered960 count43 947

theorem covered962 : Covered 962 := addRow covered961 count191 919

theorem covered963 : Covered 963 := addRow covered962 count53 947

theorem covered964 : Covered 964 := addRow covered963 count103 937

theorem covered965 : Covered 965 := addRow covered964 count37 953

theorem covered966 : Covered 966 := addRow covered965 count157 929

theorem covered967 : Covered 967 := addRow covered966 count463 877

theorem covered968 : Covered 968 := addRow covered967 count47 953

theorem covered969 : Covered 969 := addRow covered968 count641 853

theorem covered970 : Covered 970 := addRow covered969 count487 877

theorem covered971 : Covered 971 := addRow covered970 count181 929

theorem covered972 : Covered 972 := addRow covered971 count149 937

theorem covered973 : Covered 973 := addRow covered972 count317 907

theorem covered974 : Covered 974 := addRow covered973 count257 919

theorem covered975 : Covered 975 := addRow covered974 count163 937

theorem covered976 : Covered 976 := addRow covered975 count23 967

theorem covered977 : Covered 977 := addRow covered976 count173 937

theorem covered978 : Covered 978 := addRow covered977 count227 929

theorem covered979 : Covered 979 := addRow covered978 count19 971

theorem covered980 : Covered 980 := addRow covered979 count103 953

theorem covered981 : Covered 981 := addRow covered980 count29 971

theorem covered982 : Covered 982 := addRow covered981 count179 941

theorem covered983 : Covered 983 := addRow covered982 count13 977

theorem covered984 : Covered 984 := addRow covered983 count257 929

theorem covered985 : Covered 985 := addRow covered984 count131 953

theorem covered986 : Covered 986 := addRow covered985 count23 977

theorem covered987 : Covered 987 := addRow covered986 count7 983

theorem covered988 : Covered 988 := addRow covered987 count73 967

theorem covered989 : Covered 989 := addRow covered988 count239 937

theorem covered990 : Covered 990 := addRow covered989 count17 983

theorem covered991 : Covered 991 := addRow covered990 count89 967

theorem covered992 : Covered 992 := addRow covered991 count167 953

theorem covered993 : Covered 993 := addRow covered992 count239 941

theorem covered994 : Covered 994 := addRow covered993 count587 887

theorem covered995 : Covered 995 := addRow covered994 count457 907

theorem covered996 : Covered 996 := addRow covered995 count439 911

theorem covered997 : Covered 997 := addRow covered996 count229 947

theorem covered998 : Covered 998 := addRow covered997 count233 947

theorem covered999 : Covered 999 := addRow covered998 count3 997

theorem covered1000 : Covered 1000 := addRow covered999 count811 859

theorem covered1001 : Covered 1001 := addRow covered1000 count113 971

theorem covered1002 : Covered 1002 := addRow covered1001 count227 953

theorem covered1003 : Covered 1003 := addRow covered1002 count503 907

theorem covered1004 : Covered 1004 := addRow covered1003 count73 983

theorem covered1005 : Covered 1005 := addRow covered1004 count107 977

theorem covered1006 : Covered 1006 := addRow covered1005 count109 977

theorem covered1007 : Covered 1007 := addRow covered1006 count457 919

theorem covered1008 : Covered 1008 := addRow covered1007 count509 911

theorem covered1009 : Covered 1009 := addRow covered1008 count101 983

theorem covered1010 : Covered 1010 := addRow covered1009 count103 983

theorem covered1011 : Covered 1011 := addRow covered1010 count43 997

theorem covered1012 : Covered 1012 := addRow covered1011 count487 919

theorem covered1013 : Covered 1013 := addRow covered1012 count491 919

theorem covered1014 : Covered 1014 := addRow covered1013 count59 997

theorem covered1015 : Covered 1015 := addRow covered1014 count337 947

theorem covered1016 : Covered 1016 := addRow covered1015 count137 983

theorem covered1017 : Covered 1017 := addRow covered1016 count457 929

theorem covered1018 : Covered 1018 := addRow covered1017 count179 977

theorem covered1019 : Covered 1019 := addRow covered1018 count223 971

theorem covered1020 : Covered 1020 := addRow covered1019 count31 1009

theorem covered1021 : Covered 1021 := addRow covered1020 count89 997

theorem covered1022 : Covered 1022 := addRow covered1021 count257 967

theorem covered1023 : Covered 1023 := addRow covered1022 count173 983

theorem covered1024 : Covered 1024 := addRow covered1023 count47 1009

theorem covered1025 : Covered 1025 := addRow covered1024 count139 991

theorem covered1026 : Covered 1026 := addRow covered1025 count587 919

theorem covered1027 : Covered 1027 := addRow covered1026 count43 1013

theorem covered1028 : Covered 1028 := addRow covered1027 count127 997

theorem covered1029 : Covered 1029 := addRow covered1028 count19 1021

theorem covered1030 : Covered 1030 := addRow covered1029 count211 983

theorem covered1031 : Covered 1031 := addRow covered1030 count37 1019

theorem covered1032 : Covered 1032 := addRow covered1031 count439 947

theorem covered1033 : Covered 1033 := addRow covered1032 count71 1013

theorem covered1034 : Covered 1034 := addRow covered1033 count73 1013

theorem covered1035 : Covered 1035 := addRow covered1034 count101 1009

theorem covered1036 : Covered 1036 := addRow covered1035 count241 983

theorem covered1037 : Covered 1037 := addRow covered1036 count7 1033

theorem covered1038 : Covered 1038 := addRow covered1037 count67 1019

theorem covered1039 : Covered 1039 := addRow covered1038 count557 937

theorem covered1040 : Covered 1040 := addRow covered1039 count307 977

theorem covered1041 : Covered 1041 := addRow covered1040 count107 1013

theorem covered1042 : Covered 1042 := addRow covered1041 count23 1033

theorem covered1043 : Covered 1043 := addRow covered1042 count79 1021

theorem covered1044 : Covered 1044 := addRow covered1043 count467 953

theorem covered1045 : Covered 1045 := addRow covered1044 count89 1021

theorem covered1046 : Covered 1046 := addRow covered1045 count17 1039

theorem covered1047 : Covered 1047 := addRow covered1046 count53 1031

theorem covered1048 : Covered 1048 := addRow covered1047 count103 1021

theorem covered1049 : Covered 1049 := addRow covered1048 count53 1033

theorem covered1050 : Covered 1050 := addRow covered1049 count109 1021

theorem covered1051 : Covered 1051 := addRow covered1050 count163 1013

theorem covered1052 : Covered 1052 := addRow covered1051 count67 1033

theorem covered1053 : Covered 1053 := addRow covered1052 count7 1049

theorem covered1054 : Covered 1054 := addRow covered1053 count5 1051

theorem covered1055 : Covered 1055 := addRow covered1054 count89 1031

theorem covered1056 : Covered 1056 := addRow covered1055 count157 1019

theorem covered1057 : Covered 1057 := addRow covered1056 count61 1039

theorem covered1058 : Covered 1058 := addRow covered1057 count97 1033

theorem covered1059 : Covered 1059 := addRow covered1058 count71 1039

theorem covered1060 : Covered 1060 := addRow covered1059 count211 1013

theorem covered1061 : Covered 1061 := addRow covered1060 count37 1049

theorem covered1062 : Covered 1062 := addRow covered1061 count313 997

theorem covered1063 : Covered 1063 := addRow covered1062 count359 991

theorem covered1064 : Covered 1064 := addRow covered1063 count919 907

theorem covered1065 : Covered 1065 := addRow covered1064 count337 997

theorem covered1066 : Covered 1066 := addRow covered1065 count149 1031

theorem covered1067 : Covered 1067 := addRow covered1066 count61 1049

theorem covered1068 : Covered 1068 := addRow covered1067 count59 1051

theorem covered1069 : Covered 1069 := addRow covered1068 count71 1049

theorem covered1070 : Covered 1070 := addRow covered1069 count23 1061

theorem covered1071 : Covered 1071 := addRow covered1070 count271 1013

theorem covered1072 : Covered 1072 := addRow covered1071 count23 1063

theorem covered1073 : Covered 1073 := addRow covered1072 count79 1051

theorem covered1074 : Covered 1074 := addRow covered1073 count389 997

theorem covered1075 : Covered 1075 := addRow covered1074 count37 1063

theorem covered1076 : Covered 1076 := addRow covered1075 count17 1069

theorem covered1077 : Covered 1077 := addRow covered1076 count107 1049

theorem covered1078 : Covered 1078 := addRow covered1077 count47 1063

theorem covered1079 : Covered 1079 := addRow covered1078 count1321 863

theorem covered1080 : Covered 1080 := addRow covered1079 count31 1069

theorem covered1081 : Covered 1081 := addRow covered1080 count61 1063

theorem covered1082 : Covered 1082 := addRow covered1081 count41 1069

theorem covered1083 : Covered 1083 := addRow covered1082 count1049 907

theorem covered1084 : Covered 1084 := addRow covered1083 count449 997

theorem covered1085 : Covered 1085 := addRow covered1084 count911 929

theorem covered1086 : Covered 1086 := addRow covered1085 count241 1033

theorem covered1087 : Covered 1087 := addRow covered1086 count61 1069

theorem covered1088 : Covered 1088 := addRow covered1087 count401 1009

theorem covered1089 : Covered 1089 := addRow covered1088 count1459 857

theorem covered1090 : Covered 1090 := addRow covered1089 count677 967

theorem covered1091 : Covered 1091 := addRow covered1090 count173 1051

theorem covered1092 : Covered 1092 := addRow covered1091 count277 1033

theorem covered1093 : Covered 1093 := addRow covered1092 count13 1087

theorem covered1094 : Covered 1094 := addRow covered1093 count509 997

theorem covered1095 : Covered 1095 := addRow covered1094 count131 1063

theorem covered1096 : Covered 1096 := addRow covered1095 count23 1087

theorem covered1097 : Covered 1097 := addRow covered1096 count7 1093

theorem covered1098 : Covered 1098 := addRow covered1097 count389 1021

theorem covered1099 : Covered 1099 := addRow covered1098 count3 1097

theorem covered1100 : Covered 1100 := addRow covered1099 count17 1093

theorem covered1101 : Covered 1101 := addRow covered1100 count29 1091

theorem covered1102 : Covered 1102 := addRow covered1101 count233 1051

theorem covered1103 : Covered 1103 := addRow covered1102 count13 1097

theorem covered1104 : Covered 1104 := addRow covered1103 count31 1093

theorem covered1105 : Covered 1105 := addRow covered1104 count37 1093

theorem covered1106 : Covered 1106 := addRow covered1105 count23 1097

theorem covered1107 : Covered 1107 := addRow covered1106 count7 1103

theorem covered1108 : Covered 1108 := addRow covered1107 count347 1039

theorem covered1109 : Covered 1109 := addRow covered1108 count223 1061

theorem covered1110 : Covered 1110 := addRow covered1109 count17 1103

theorem covered1111 : Covered 1111 := addRow covered1110 count61 1093

theorem covered1112 : Covered 1112 := addRow covered1111 count283 1051

theorem covered1113 : Covered 1113 := addRow covered1112 count839 967

theorem covered1114 : Covered 1114 := addRow covered1113 count11 1109

theorem covered1115 : Covered 1115 := addRow covered1114 count89 1091

theorem covered1116 : Covered 1116 := addRow covered1115 count83 1093

theorem covered1117 : Covered 1117 := addRow covered1116 count337 1049

theorem covered1118 : Covered 1118 := addRow covered1117 count103 1091

theorem covered1119 : Covered 1119 := addRow covered1118 count3 1117

theorem covered1120 : Covered 1120 := addRow covered1119 count83 1097

theorem covered1121 : Covered 1121 := addRow covered1120 count7 1117

theorem covered1122 : Covered 1122 := addRow covered1121 count97 1097

theorem covered1123 : Covered 1123 := addRow covered1122 count13 1117

theorem covered1124 : Covered 1124 := addRow covered1123 count47 1109

theorem covered1125 : Covered 1125 := addRow covered1124 count131 1093

theorem covered1126 : Covered 1126 := addRow covered1125 count83 1103

theorem covered1127 : Covered 1127 := addRow covered1126 count7 1123

theorem covered1128 : Covered 1128 := addRow covered1127 count67 1109

theorem covered1129 : Covered 1129 := addRow covered1128 count37 1117

theorem covered1130 : Covered 1130 := addRow covered1129 count467 1039

theorem covered1131 : Covered 1131 := addRow covered1130 count163 1093

theorem covered1132 : Covered 1132 := addRow covered1131 count197 1087

theorem covered1133 : Covered 1133 := addRow covered1132 count359 1061

theorem covered1134 : Covered 1134 := addRow covered1133 count31 1123

theorem covered1135 : Covered 1135 := addRow covered1134 count181 1093

theorem covered1136 : Covered 1136 := addRow covered1135 count191 1093

theorem covered1137 : Covered 1137 := addRow covered1136 count337 1069

theorem covered1138 : Covered 1138 := addRow covered1137 count1153 947

theorem covered1139 : Covered 1139 := addRow covered1138 count53 1123

theorem covered1140 : Covered 1140 := addRow covered1139 count467 1049

theorem covered1141 : Covered 1141 := addRow covered1140 count557 1039

theorem covered1142 : Covered 1142 := addRow covered1141 count751 1009

theorem covered1143 : Covered 1143 := addRow covered1142 count71 1123

theorem covered1144 : Covered 1144 := addRow covered1143 count47 1129

theorem covered1145 : Covered 1145 := addRow covered1144 count107 1117

theorem covered1146 : Covered 1146 := addRow covered1145 count241 1093

theorem covered1147 : Covered 1147 := addRow covered1146 count1361 929

theorem covered1148 : Covered 1148 := addRow covered1147 count257 1093

theorem covered1149 : Covered 1149 := addRow covered1148 count101 1123

theorem covered1150 : Covered 1150 := addRow covered1149 count523 1051

theorem covered1151 : Covered 1151 := addRow covered1150 count139 1117

theorem covered1152 : Covered 1152 := addRow covered1151 count617 1039

theorem covered1153 : Covered 1153 := addRow covered1152 count3 1151

theorem covered1154 : Covered 1154 := addRow covered1153 count5 1151

theorem covered1155 : Covered 1155 := addRow covered1154 count3 1153

theorem covered1156 : Covered 1156 := addRow covered1155 count167 1117

theorem covered1157 : Covered 1157 := addRow covered1156 count787 1019

theorem covered1158 : Covered 1158 := addRow covered1157 count313 1093

theorem covered1159 : Covered 1159 := addRow covered1158 count151 1123

theorem covered1160 : Covered 1160 := addRow covered1159 count127 1129

theorem covered1161 : Covered 1161 := addRow covered1160 count29 1151

theorem covered1162 : Covered 1162 := addRow covered1161 count23 1153

theorem covered1163 : Covered 1163 := addRow covered1162 count317 1097

theorem covered1164 : Covered 1164 := addRow covered1163 count283 1103

theorem covered1165 : Covered 1165 := addRow covered1164 count43 1151

theorem covered1166 : Covered 1166 := addRow covered1165 count41 1153

theorem covered1167 : Covered 1167 := addRow covered1166 count311 1103

theorem covered1168 : Covered 1168 := addRow covered1167 count233 1117

theorem covered1169 : Covered 1169 := addRow covered1168 count13 1163

theorem covered1170 : Covered 1170 := addRow covered1169 count17 1163

theorem covered1171 : Covered 1171 := addRow covered1170 count181 1129

theorem covered1172 : Covered 1172 := addRow covered1171 count23 1163

theorem covered1173 : Covered 1173 := addRow covered1172 count71 1153

theorem covered1174 : Covered 1174 := addRow covered1173 count5 1171

theorem covered1175 : Covered 1175 := addRow covered1174 count397 1097

theorem covered1176 : Covered 1176 := addRow covered1175 count211 1129

theorem covered1177 : Covered 1177 := addRow covered1176 count337 1109

theorem covered1178 : Covered 1178 := addRow covered1177 count419 1097

theorem covered1179 : Covered 1179 := addRow covered1178 count263 1123

theorem covered1180 : Covered 1180 := addRow covered1179 count23 1171

theorem covered1181 : Covered 1181 := addRow covered1180 count61 1163

theorem covered1182 : Covered 1182 := addRow covered1181 count1103 997

theorem covered1183 : Covered 1183 := addRow covered1182 count757 1049

theorem covered1184 : Covered 1184 := addRow covered1183 count5 1181

theorem covered1185 : Covered 1185 := addRow covered1184 count131 1153

theorem covered1186 : Covered 1186 := addRow covered1185 count1031 1013

theorem covered1187 : Covered 1187 := addRow covered1186 count13 1181

theorem covered1188 : Covered 1188 := addRow covered1187 count277 1129

theorem covered1189 : Covered 1189 := addRow covered1188 count281 1129

theorem covered1190 : Covered 1190 := addRow covered1189 count157 1153

theorem covered1191 : Covered 1191 := addRow covered1190 count7 1187

theorem covered1192 : Covered 1192 := addRow covered1191 count499 1097

theorem covered1193 : Covered 1193 := addRow covered1192 count503 1097

theorem covered1194 : Covered 1194 := addRow covered1193 count389 1117

theorem covered1195 : Covered 1195 := addRow covered1194 count43 1181

theorem covered1196 : Covered 1196 := addRow covered1195 count563 1093

theorem covered1197 : Covered 1197 := addRow covered1196 count199 1151

theorem covered1198 : Covered 1198 := addRow covered1197 count103 1171

theorem covered1199 : Covered 1199 := addRow covered1198 count37 1187

theorem covered1200 : Covered 1200 := addRow covered1199 count211 1153

theorem covered1201 : Covered 1201 := addRow covered1200 count113 1171

theorem covered1202 : Covered 1202 := addRow covered1201 count487 1109

theorem covered1203 : Covered 1203 := addRow covered1202 count491 1109

theorem covered1204 : Covered 1204 := addRow covered1203 count31 1193

theorem covered1205 : Covered 1205 := addRow covered1204 count139 1171

theorem covered1206 : Covered 1206 := addRow covered1205 count823 1063

theorem covered1207 : Covered 1207 := addRow covered1206 count263 1151

theorem covered1208 : Covered 1208 := addRow covered1207 count103 1181

theorem covered1209 : Covered 1209 := addRow covered1208 count163 1171

theorem covered1210 : Covered 1210 := addRow covered1209 count23 1201

theorem covered1211 : Covered 1211 := addRow covered1210 count223 1163

theorem covered1212 : Covered 1212 := addRow covered1211 count97 1187

theorem covered1213 : Covered 1213 := addRow covered1212 count1163 1021

theorem covered1214 : Covered 1214 := addRow covered1213 count1087 1033

theorem covered1215 : Covered 1215 := addRow covered1214 count193 1171

theorem covered1216 : Covered 1216 := addRow covered1215 count727 1087

theorem covered1217 : Covered 1217 := addRow covered1216 count251 1163

theorem covered1218 : Covered 1218 := addRow covered1217 count11 1213

theorem covered1219 : Covered 1219 := addRow covered1218 count557 1117

theorem covered1220 : Covered 1220 := addRow covered1219 count467 1129

theorem covered1221 : Covered 1221 := addRow covered1220 count7 1217

theorem covered1222 : Covered 1222 := addRow covered1221 count73 1201

theorem covered1223 : Covered 1223 := addRow covered1222 count113 1193

theorem covered1224 : Covered 1224 := addRow covered1223 count83 1201

theorem covered1225 : Covered 1225 := addRow covered1224 count163 1187

theorem covered1226 : Covered 1226 := addRow covered1225 count797 1087

theorem covered1227 : Covered 1227 := addRow covered1226 count43 1213

theorem covered1228 : Covered 1228 := addRow covered1227 count1187 1033

theorem covered1229 : Covered 1229 := addRow covered1228 count541 1129

theorem covered1230 : Covered 1230 := addRow covered1229 count109 1201

theorem covered1231 : Covered 1231 := addRow covered1230 count61 1213

theorem covered1232 : Covered 1232 := addRow covered1231 count233 1181

theorem covered1233 : Covered 1233 := addRow covered1232 count71 1213

theorem covered1234 : Covered 1234 := addRow covered1233 count353 1163

theorem covered1235 : Covered 1235 := addRow covered1234 count139 1201

theorem covered1236 : Covered 1236 := addRow covered1235 count67 1217

theorem covered1237 : Covered 1237 := addRow covered1236 count193 1193

theorem covered1238 : Covered 1238 := addRow covered1237 count97 1213

theorem covered1239 : Covered 1239 := addRow covered1238 count163 1201

theorem covered1240 : Covered 1240 := addRow covered1239 count859 1091

theorem covered1241 : Covered 1241 := addRow covered1240 count61 1223

theorem covered1242 : Covered 1242 := addRow covered1241 count227 1193

theorem covered1243 : Covered 1243 := addRow covered1242 count293 1181

theorem covered1244 : Covered 1244 := addRow covered1243 count127 1213

theorem covered1245 : Covered 1245 := addRow covered1244 count19 1237

theorem covered1246 : Covered 1246 := addRow covered1245 count83 1223

theorem covered1247 : Covered 1247 := addRow covered1246 count53 1231

theorem covered1248 : Covered 1248 := addRow covered1247 count691 1123

theorem covered1249 : Covered 1249 := addRow covered1248 count37 1237

theorem covered1250 : Covered 1250 := addRow covered1249 count307 1187

theorem covered1251 : Covered 1251 := addRow covered1250 count163 1213

theorem covered1252 : Covered 1252 := addRow covered1251 count47 1237

theorem covered1253 : Covered 1253 := addRow covered1252 count7 1249

theorem covered1254 : Covered 1254 := addRow covered1253 count127 1223

theorem covered1255 : Covered 1255 := addRow covered1254 count4783 613

theorem covered1256 : Covered 1256 := addRow covered1255 count797 1117

theorem covered1257 : Covered 1257 := addRow covered1256 count193 1213

theorem covered1258 : Covered 1258 := addRow covered1257 count73 1237

theorem covered1259 : Covered 1259 := addRow covered1258 count359 1187

theorem covered1260 : Covered 1260 := addRow covered1259 count109 1231

theorem covered1261 : Covered 1261 := addRow covered1260 count163 1223

theorem covered1262 : Covered 1262 := addRow covered1261 count97 1237

theorem covered1263 : Covered 1263 := addRow covered1262 count293 1201

theorem covered1264 : Covered 1264 := addRow covered1263 count103 1237

theorem covered1265 : Covered 1265 := addRow covered1264 count1973 967

theorem covered1266 : Covered 1266 := addRow covered1265 count157 1229

theorem covered1267 : Covered 1267 := addRow covered1266 count61 1249

theorem covered1268 : Covered 1268 := addRow covered1267 count127 1237

theorem covered1269 : Covered 1269 := addRow covered1268 count1487 1033

theorem covered1270 : Covered 1270 := addRow covered1269 count1499 1031

theorem covered1271 : Covered 1271 := addRow covered1270 count139 1237

theorem covered1272 : Covered 1272 := addRow covered1271 count149 1237

theorem covered1273 : Covered 1273 := addRow covered1272 count281 1213

theorem covered1274 : Covered 1274 := addRow covered1273 count47 1259

theorem covered1275 : Covered 1275 := addRow covered1274 count101 1249

theorem covered1276 : Covered 1276 := addRow covered1275 count277 1217

theorem covered1277 : Covered 1277 := addRow covered1276 count173 1237

theorem covered1278 : Covered 1278 := addRow covered1277 count907 1123

theorem covered1279 : Covered 1279 := addRow covered1278 count2029 971

theorem covered1280 : Covered 1280 := addRow covered1279 count127 1249

theorem covered1281 : Covered 1281 := addRow covered1280 count7 1277

theorem covered1282 : Covered 1282 := addRow covered1281 count5 1279

theorem covered1283 : Covered 1283 := addRow covered1282 count463 1193

theorem covered1284 : Covered 1284 := addRow covered1283 count283 1223

theorem covered1285 : Covered 1285 := addRow covered1284 count293 1223

theorem covered1286 : Covered 1286 := addRow covered1285 count157 1249

theorem covered1287 : Covered 1287 := addRow covered1286 count29 1277

theorem covered1288 : Covered 1288 := addRow covered1287 count277 1229

theorem covered1289 : Covered 1289 := addRow covered1288 count383 1213

theorem covered1290 : Covered 1290 := addRow covered1289 count31 1279

theorem covered1291 : Covered 1291 := addRow covered1290 count809 1151

theorem covered1292 : Covered 1292 := addRow covered1291 count23 1283

theorem covered1293 : Covered 1293 := addRow covered1292 count383 1217

theorem covered1294 : Covered 1294 := addRow covered1293 count197 1249

theorem covered1295 : Covered 1295 := addRow covered1294 count151 1259

theorem covered1296 : Covered 1296 := addRow covered1295 count17 1289

theorem covered1297 : Covered 1297 := addRow covered1296 count61 1279

theorem covered1298 : Covered 1298 := addRow covered1297 count73 1277

theorem covered1299 : Covered 1299 := addRow covered1298 count19 1291

theorem covered1300 : Covered 1300 := addRow covered1299 count653 1181

theorem covered1301 : Covered 1301 := addRow covered1300 count457 1213

theorem covered1302 : Covered 1302 := addRow covered1301 count67 1283

theorem covered1303 : Covered 1303 := addRow covered1302 count13 1297

theorem covered1304 : Covered 1304 := addRow covered1303 count5 1301

theorem covered1305 : Covered 1305 := addRow covered1304 count3 1303

theorem covered1306 : Covered 1306 := addRow covered1305 count109 1277

theorem covered1307 : Covered 1307 := addRow covered1306 count7 1303

theorem covered1308 : Covered 1308 := addRow covered1307 count59 1291

theorem covered1309 : Covered 1309 := addRow covered1308 count3 1307

theorem covered1310 : Covered 1310 := addRow covered1309 count103 1283

theorem covered1311 : Covered 1311 := addRow covered1310 count43 1297

theorem covered1312 : Covered 1312 := addRow covered1311 count73 1291

theorem covered1313 : Covered 1313 := addRow covered1312 count53 1297

theorem covered1314 : Covered 1314 := addRow covered1313 count31 1303

theorem covered1315 : Covered 1315 := addRow covered1314 count37 1303

theorem covered1316 : Covered 1316 := addRow covered1315 count67 1297

theorem covered1317 : Covered 1317 := addRow covered1316 count443 1231

theorem covered1318 : Covered 1318 := addRow covered1317 count47 1303

theorem covered1319 : Covered 1319 := addRow covered1318 count79 1297

theorem covered1320 : Covered 1320 := addRow covered1319 count859 1171

theorem covered1321 : Covered 1321 := addRow covered1320 count43 1307

theorem covered1322 : Covered 1322 := addRow covered1321 count197 1277

theorem covered1323 : Covered 1323 := addRow covered1322 count601 1213

theorem covered1324 : Covered 1324 := addRow covered1323 count73 1303

theorem covered1325 : Covered 1325 := addRow covered1324 count613 1213

theorem covered1326 : Covered 1326 := addRow covered1325 count83 1303

theorem covered1327 : Covered 1327 := addRow covered1326 count13 1321

theorem covered1328 : Covered 1328 := addRow covered1327 count127 1297

theorem covered1329 : Covered 1329 := addRow covered1328 count19 1321

theorem covered1330 : Covered 1330 := addRow covered1329 count31 1319

theorem covered1331 : Covered 1331 := addRow covered1330 count7 1327

theorem covered1332 : Covered 1332 := addRow covered1331 count149 1297

theorem covered1333 : Covered 1333 := addRow covered1332 count13 1327

theorem covered1334 : Covered 1334 := addRow covered1333 count103 1307

theorem covered1335 : Covered 1335 := addRow covered1334 count43 1321

theorem covered1336 : Covered 1336 := addRow covered1335 count23 1327

theorem covered1337 : Covered 1337 := addRow covered1336 count113 1307

theorem covered1338 : Covered 1338 := addRow covered1337 count67 1319

theorem covered1339 : Covered 1339 := addRow covered1338 count37 1327

theorem covered1340 : Covered 1340 := addRow covered1339 count1327 1123

theorem covered1341 : Covered 1341 := addRow covered1340 count139 1307

theorem covered1342 : Covered 1342 := addRow covered1341 count197 1297

theorem covered1343 : Covered 1343 := addRow covered1342 count577 1237

theorem covered1344 : Covered 1344 := addRow covered1343 count59 1327

theorem covered1345 : Covered 1345 := addRow covered1344 count89 1321

theorem covered1346 : Covered 1346 := addRow covered1345 count167 1307

theorem covered1347 : Covered 1347 := addRow covered1346 count733 1217

theorem covered1348 : Covered 1348 := addRow covered1347 count103 1321

theorem covered1349 : Covered 1349 := addRow covered1348 count79 1327

theorem covered1350 : Covered 1350 := addRow covered1349 count83 1327

theorem covered1351 : Covered 1351 := addRow covered1350 count557 1249

theorem covered1352 : Covered 1352 := addRow covered1351 count97 1327

theorem covered1353 : Covered 1353 := addRow covered1352 count199 1307

theorem covered1354 : Covered 1354 := addRow covered1353 count643 1237

theorem covered1355 : Covered 1355 := addRow covered1354 count397 1277

theorem covered1356 : Covered 1356 := addRow covered1355 count277 1297

theorem covered1357 : Covered 1357 := addRow covered1356 count373 1283

theorem covered1358 : Covered 1358 := addRow covered1357 count727 1229

theorem covered1359 : Covered 1359 := addRow covered1358 count239 1307

theorem covered1360 : Covered 1360 := addRow covered1359 count547 1259

theorem covered1361 : Covered 1361 := addRow covered1360 count173 1321

theorem covered1362 : Covered 1362 := addRow covered1361 count353 1291

theorem covered1363 : Covered 1363 := addRow covered1362 count3 1361

theorem covered1364 : Covered 1364 := addRow covered1363 count197 1319

theorem covered1365 : Covered 1365 := addRow covered1364 count293 1303

theorem covered1366 : Covered 1366 := addRow covered1365 count167 1327

theorem covered1367 : Covered 1367 := addRow covered1366 count383 1291

theorem covered1368 : Covered 1368 := addRow covered1367 count179 1327

theorem covered1369 : Covered 1369 := addRow covered1368 count293 1307

theorem covered1370 : Covered 1370 := addRow covered1369 count883 1217

theorem covered1371 : Covered 1371 := addRow covered1370 count229 1321

theorem covered1372 : Covered 1372 := addRow covered1371 count461 1283

theorem covered1373 : Covered 1373 := addRow covered1372 count2713 977

theorem covered1374 : Covered 1374 := addRow covered1373 count353 1303

theorem covered1375 : Covered 1375 := addRow covered1374 count3 1373

theorem covered1376 : Covered 1376 := addRow covered1375 count367 1303

theorem covered1377 : Covered 1377 := addRow covered1376 count53 1361

theorem covered1378 : Covered 1378 := addRow covered1377 count59 1361

theorem covered1379 : Covered 1379 := addRow covered1378 count13 1373

theorem covered1380 : Covered 1380 := addRow covered1379 count367 1307

theorem covered1381 : Covered 1381 := addRow covered1380 count43 1367

theorem covered1382 : Covered 1382 := addRow covered1381 count47 1367

theorem covered1383 : Covered 1383 := addRow covered1382 count53 1367

theorem covered1384 : Covered 1384 := addRow covered1383 count5 1381

theorem covered1385 : Covered 1385 := addRow covered1384 count37 1373

theorem covered1386 : Covered 1386 := addRow covered1385 count41 1373

theorem covered1387 : Covered 1387 := addRow covered1386 count337 1319

theorem covered1388 : Covered 1388 := addRow covered1387 count47 1373

theorem covered1389 : Covered 1389 := addRow covered1388 count79 1367

theorem covered1390 : Covered 1390 := addRow covered1389 count523 1291

theorem covered1391 : Covered 1391 := addRow covered1390 count29 1381

theorem covered1392 : Covered 1392 := addRow covered1391 count353 1321

theorem covered1393 : Covered 1393 := addRow covered1392 count317 1327

theorem covered1394 : Covered 1394 := addRow covered1393 count73 1373

theorem covered1395 : Covered 1395 := addRow covered1394 count43 1381

theorem covered1396 : Covered 1396 := addRow covered1395 count347 1327

theorem covered1397 : Covered 1397 := addRow covered1396 count2053 1087

theorem covered1398 : Covered 1398 := addRow covered1397 count127 1367

theorem covered1399 : Covered 1399 := addRow covered1398 count101 1373

theorem covered1400 : Covered 1400 := addRow covered1399 count2437 1039

theorem covered1401 : Covered 1401 := addRow covered1400 count139 1367

theorem covered1402 : Covered 1402 := addRow covered1401 count149 1367

theorem covered1403 : Covered 1403 := addRow covered1402 count7 1399

theorem covered1404 : Covered 1404 := addRow covered1403 count11 1399

theorem covered1405 : Covered 1405 := addRow covered1404 count673 1283

theorem covered1406 : Covered 1406 := addRow covered1405 count439 1321

theorem covered1407 : Covered 1407 := addRow covered1406 count1061 1229

theorem covered1408 : Covered 1408 := addRow covered1407 count179 1367

theorem covered1409 : Covered 1409 := addRow covered1408 count577 1303

theorem covered1410 : Covered 1410 := addRow covered1409 count617 1297

theorem covered1411 : Covered 1411 := addRow covered1410 count113 1381

theorem covered1412 : Covered 1412 := addRow covered1411 count5 1409

theorem covered1413 : Covered 1413 := addRow covered1412 count173 1373

theorem covered1414 : Covered 1414 := addRow covered1413 count11 1409

theorem covered1415 : Covered 1415 := addRow covered1414 count1231 1213

theorem covered1416 : Covered 1416 := addRow covered1415 count653 1297

theorem covered1417 : Covered 1417 := addRow covered1416 count229 1367

theorem covered1418 : Covered 1418 := addRow covered1417 count233 1367

theorem covered1419 : Covered 1419 := addRow covered1418 count479 1327

theorem covered1420 : Covered 1420 := addRow covered1419 count487 1327

theorem covered1421 : Covered 1421 := addRow covered1420 count37 1409

theorem covered1422 : Covered 1422 := addRow covered1421 count227 1373

theorem covered1423 : Covered 1423 := addRow covered1422 count971 1259

theorem covered1424 : Covered 1424 := addRow covered1423 count563 1321

theorem covered1425 : Covered 1425 := addRow covered1424 count193 1381

theorem covered1426 : Covered 1426 := addRow covered1425 count277 1367

theorem covered1427 : Covered 1427 := addRow covered1426 count107 1399

theorem covered1428 : Covered 1428 := addRow covered1427 count2153 1103

theorem covered1429 : Covered 1429 := addRow covered1428 count557 1327

theorem covered1430 : Covered 1430 := addRow covered1429 count307 1367

theorem covered1431 : Covered 1431 := addRow covered1430 count271 1373

theorem covered1432 : Covered 1432 := addRow covered1431 count23 1423

theorem covered1433 : Covered 1433 := addRow covered1432 count743 1301

theorem covered1434 : Covered 1434 := addRow covered1433 count97 1409

theorem covered1435 : Covered 1435 := addRow covered1434 count19 1427

theorem covered1436 : Covered 1436 := addRow covered1435 count17 1429

theorem covered1437 : Covered 1437 := addRow covered1436 count107 1409

theorem covered1438 : Covered 1438 := addRow covered1437 count907 1283

theorem covered1439 : Covered 1439 := addRow covered1438 count13 1433

theorem covered1440 : Covered 1440 := addRow covered1439 count823 1297

theorem covered1441 : Covered 1441 := addRow covered1440 count787 1303

theorem covered1442 : Covered 1442 := addRow covered1441 count47 1427

theorem covered1443 : Covered 1443 := addRow covered1442 count7 1439

theorem covered1444 : Covered 1444 := addRow covered1443 count197 1399

theorem covered1445 : Covered 1445 := addRow covered1444 count1283 1237

theorem covered1446 : Covered 1446 := addRow covered1445 count41 1433

theorem covered1447 : Covered 1447 := addRow covered1446 count971 1283

theorem covered1448 : Covered 1448 := addRow covered1447 count709 1321

theorem covered1449 : Covered 1449 := addRow covered1448 count79 1427

theorem covered1450 : Covered 1450 := addRow covered1449 count2239 1117

theorem covered1451 : Covered 1451 := addRow covered1450 count61 1433

theorem covered1452 : Covered 1452 := addRow covered1451 count191 1409

theorem covered1453 : Covered 1453 := addRow covered1452 count479 1361

theorem covered1454 : Covered 1454 := addRow covered1453 count73 1433

theorem covered1455 : Covered 1455 := addRow covered1454 count881 1303

theorem covered1456 : Covered 1456 := addRow covered1455 count83 1433

theorem covered1457 : Covered 1457 := addRow covered1456 count271 1399

theorem covered1458 : Covered 1458 := addRow covered1457 count67 1439

theorem covered1459 : Covered 1459 := addRow covered1458 count151 1423

theorem covered1460 : Covered 1460 := addRow covered1459 count23 1451

theorem covered1461 : Covered 1461 := addRow covered1460 count1759 1187

theorem covered1462 : Covered 1462 := addRow covered1461 count47 1447

theorem covered1463 : Covered 1463 := addRow covered1462 count113 1433

theorem covered1464 : Covered 1464 := addRow covered1463 count59 1447

theorem covered1465 : Covered 1465 := addRow covered1464 count43 1451

theorem covered1466 : Covered 1466 := addRow covered1465 count41 1453

theorem covered1467 : Covered 1467 := addRow covered1466 count107 1439

theorem covered1468 : Covered 1468 := addRow covered1467 count167 1429

theorem covered1469 : Covered 1469 := addRow covered1468 count53 1453

theorem covered1470 : Covered 1470 := addRow covered1469 count599 1361

theorem covered1471 : Covered 1471 := addRow covered1470 count163 1433

theorem covered1472 : Covered 1472 := addRow covered1471 count167 1433

theorem covered1473 : Covered 1473 := addRow covered1472 count3 1471

theorem covered1474 : Covered 1474 := addRow covered1473 count47 1459

theorem covered1475 : Covered 1475 := addRow covered1474 count593 1367

theorem covered1476 : Covered 1476 := addRow covered1475 count157 1439

theorem covered1477 : Covered 1477 := addRow covered1476 count229 1427

theorem covered1478 : Covered 1478 := addRow covered1477 count97 1453

theorem covered1479 : Covered 1479 := addRow covered1478 count577 1373

theorem covered1480 : Covered 1480 := addRow covered1479 count23 1471

theorem covered1481 : Covered 1481 := addRow covered1480 count223 1433

theorem covered1482 : Covered 1482 := addRow covered1481 count149 1447

theorem covered1483 : Covered 1483 := addRow covered1482 count971 1319

theorem covered1484 : Covered 1484 := addRow covered1483 count1741 1213

theorem covered1485 : Covered 1485 := addRow covered1484 count569 1381

theorem covered1486 : Covered 1486 := addRow covered1485 count149 1451

theorem covered1487 : Covered 1487 := addRow covered1486 count13 1481

theorem covered1488 : Covered 1488 := addRow covered1487 count11 1483

theorem covered1489 : Covered 1489 := addRow covered1488 count2029 1181

theorem covered1490 : Covered 1490 := addRow covered1489 count677 1367

theorem covered1491 : Covered 1491 := addRow covered1490 count7 1487

theorem covered1492 : Covered 1492 := addRow covered1491 count5 1489

theorem covered1493 : Covered 1493 := addRow covered1492 count79 1471

theorem covered1494 : Covered 1494 := addRow covered1493 count1787 1217

theorem covered1495 : Covered 1495 := addRow covered1494 count19 1487

theorem covered1496 : Covered 1496 := addRow covered1495 count17 1489

theorem covered1497 : Covered 1497 := addRow covered1496 count29 1487

theorem covered1498 : Covered 1498 := addRow covered1497 count103 1471

theorem covered1499 : Covered 1499 := addRow covered1498 count13 1493

theorem covered1500 : Covered 1500 := addRow covered1499 count1297 1289

theorem covered1501 : Covered 1501 := addRow covered1500 count557 1399

theorem covered1502 : Covered 1502 := addRow covered1501 count23 1493

theorem covered1503 : Covered 1503 := addRow covered1502 count7 1499

theorem covered1504 : Covered 1504 := addRow covered1503 count59 1487

theorem covered1505 : Covered 1505 := addRow covered1504 count1213 1307

theorem covered1506 : Covered 1506 := addRow covered1505 count17 1499

theorem covered1507 : Covered 1507 := addRow covered1506 count61 1489

theorem covered1508 : Covered 1508 := addRow covered1507 count709 1381

theorem covered1509 : Covered 1509 := addRow covered1508 count53 1493

theorem covered1510 : Covered 1510 := addRow covered1509 count547 1409

theorem covered1511 : Covered 1511 := addRow covered1510 count173 1471

theorem covered1512 : Covered 1512 := addRow covered1511 count241 1459

theorem covered1513 : Covered 1513 := addRow covered1512 count113 1483

theorem covered1514 : Covered 1514 := addRow covered1513 count5 1511

theorem covered1515 : Covered 1515 := addRow covered1514 count457 1427

theorem covered1516 : Covered 1516 := addRow covered1515 count109 1487

theorem covered1517 : Covered 1517 := addRow covered1516 count107 1489

theorem covered1518 : Covered 1518 := addRow covered1517 count401 1439

theorem covered1519 : Covered 1519 := addRow covered1518 count163 1481

theorem covered1520 : Covered 1520 := addRow covered1519 count103 1493

theorem covered1521 : Covered 1521 := addRow covered1520 count107 1493

theorem covered1522 : Covered 1522 := addRow covered1521 count379 1447

theorem covered1523 : Covered 1523 := addRow covered1522 count173 1483

theorem covered1524 : Covered 1524 := addRow covered1523 count97 1499

theorem covered1525 : Covered 1525 := addRow covered1524 count101 1499

theorem covered1526 : Covered 1526 := addRow covered1525 count191 1483

theorem covered1527 : Covered 1527 := addRow covered1526 count373 1453

theorem covered1528 : Covered 1528 := addRow covered1527 count167 1489

theorem covered1529 : Covered 1529 := addRow covered1528 count151 1493

theorem covered1530 : Covered 1530 := addRow covered1529 count1597 1279

theorem covered1531 : Covered 1531 := addRow covered1530 count163 1493

theorem covered1532 : Covered 1532 := addRow covered1531 count23 1523

theorem covered1533 : Covered 1533 := addRow covered1532 count1307 1319

theorem covered1534 : Covered 1534 := addRow covered1533 count607 1423

theorem covered1535 : Covered 1535 := addRow covered1534 count89 1511

theorem covered1536 : Covered 1536 := addRow covered1535 count157 1499

theorem covered1537 : Covered 1537 := addRow covered1536 count263 1481

theorem covered1538 : Covered 1538 := addRow covered1537 count467 1447

theorem covered1539 : Covered 1539 := addRow covered1538 count19 1531

theorem covered1540 : Covered 1540 := addRow covered1539 count617 1427

theorem covered1541 : Covered 1541 := addRow covered1540 count421 1459

theorem covered1542 : Covered 1542 := addRow covered1541 count257 1487

theorem covered1543 : Covered 1543 := addRow covered1542 count503 1447

theorem covered1544 : Covered 1544 := addRow covered1543 count73 1523

theorem covered1545 : Covered 1545 := addRow covered1544 count3 1543

theorem covered1546 : Covered 1546 := addRow covered1545 count499 1451

theorem covered1547 : Covered 1547 := addRow covered1546 count7 1543

theorem covered1548 : Covered 1548 := addRow covered1547 count509 1451

theorem covered1549 : Covered 1549 := addRow covered1548 count163 1511

theorem covered1550 : Covered 1550 := addRow covered1549 count331 1483

theorem covered1551 : Covered 1551 := addRow covered1550 count409 1471

theorem covered1552 : Covered 1552 := addRow covered1551 count353 1481

theorem covered1553 : Covered 1553 := addRow covered1552 count359 1481

theorem covered1554 : Covered 1554 := addRow covered1553 count31 1543

theorem covered1555 : Covered 1555 := addRow covered1554 count317 1489

theorem covered1556 : Covered 1556 := addRow covered1555 count347 1487

theorem covered1557 : Covered 1557 := addRow covered1556 count337 1489

theorem covered1558 : Covered 1558 := addRow covered1557 count313 1493

theorem covered1559 : Covered 1559 := addRow covered1558 count53 1543

theorem covered1560 : Covered 1560 := addRow covered1559 count661 1439

theorem covered1561 : Covered 1561 := addRow covered1560 count113 1531

theorem covered1562 : Covered 1562 := addRow covered1561 count233 1511

theorem covered1563 : Covered 1563 := addRow covered1562 count479 1471

theorem covered1564 : Covered 1564 := addRow covered1563 count47 1549

theorem covered1565 : Covered 1565 := addRow covered1564 count139 1531

theorem covered1566 : Covered 1566 := addRow covered1565 count431 1483

theorem covered1567 : Covered 1567 := addRow covered1566 count43 1553

theorem covered1568 : Covered 1568 := addRow covered1567 count47 1553

theorem covered1569 : Covered 1569 := addRow covered1568 count101 1543

theorem covered1570 : Covered 1570 := addRow covered1569 count607 1459

theorem covered1571 : Covered 1571 := addRow covered1570 count7 1567

theorem covered1572 : Covered 1572 := addRow covered1571 count41 1559

theorem covered1573 : Covered 1573 := addRow covered1572 count3 1571

theorem covered1574 : Covered 1574 := addRow covered1573 count127 1543

theorem covered1575 : Covered 1575 := addRow covered1574 count131 1543

theorem covered1576 : Covered 1576 := addRow covered1575 count1051 1399

theorem covered1577 : Covered 1577 := addRow covered1576 count29 1567

theorem covered1578 : Covered 1578 := addRow covered1577 count461 1489

theorem covered1579 : Covered 1579 := addRow covered1578 count743 1447

theorem covered1580 : Covered 1580 := addRow covered1579 count103 1553

theorem covered1581 : Covered 1581 := addRow covered1580 count29 1571

theorem covered1582 : Covered 1582 := addRow covered1581 count739 1451

theorem covered1583 : Covered 1583 := addRow covered1582 count463 1493

theorem covered1584 : Covered 1584 := addRow covered1583 count97 1559

theorem covered1585 : Covered 1585 := addRow covered1584 count151 1549

theorem covered1586 : Covered 1586 := addRow covered1585 count17 1579

theorem covered1587 : Covered 1587 := addRow covered1586 count311 1523

theorem covered1588 : Covered 1588 := addRow covered1587 count461 1499

theorem covered1589 : Covered 1589 := addRow covered1588 count13 1583

theorem covered1590 : Covered 1590 := addRow covered1589 count17 1583

theorem covered1591 : Covered 1591 := addRow covered1590 count89 1567

theorem covered1592 : Covered 1592 := addRow covered1591 count73 1571

theorem covered1593 : Covered 1593 := addRow covered1592 count1013 1423

theorem covered1594 : Covered 1594 := addRow covered1593 count103 1567

theorem covered1595 : Covered 1595 := addRow covered1594 count107 1567

theorem covered1596 : Covered 1596 := addRow covered1595 count191 1553

theorem covered1597 : Covered 1597 := addRow covered1596 count839 1451

theorem covered1598 : Covered 1598 := addRow covered1597 count103 1571

theorem covered1599 : Covered 1599 := addRow covered1598 count3 1597

theorem covered1600 : Covered 1600 := addRow covered1599 count1753 1327

theorem covered1601 : Covered 1601 := addRow covered1600 count61 1583

theorem covered1602 : Covered 1602 := addRow covered1601 count353 1531

theorem covered1603 : Covered 1603 := addRow covered1602 count863 1453

theorem covered1604 : Covered 1604 := addRow covered1603 count73 1583

theorem covered1605 : Covered 1605 := addRow covered1604 count929 1447

theorem covered1606 : Covered 1606 := addRow covered1605 count1093 1423

theorem covered1607 : Covered 1607 := addRow covered1606 count383 1531

theorem covered1608 : Covered 1608 := addRow covered1607 count277 1549

theorem covered1609 : Covered 1609 := addRow covered1608 count601 1499

theorem covered1610 : Covered 1610 := addRow covered1609 count661 1489

theorem covered1611 : Covered 1611 := addRow covered1610 count173 1571

theorem covered1612 : Covered 1612 := addRow covered1611 count47 1597

theorem covered1613 : Covered 1613 := addRow covered1612 count281 1553

theorem covered1614 : Covered 1614 := addRow covered1613 count59 1597

theorem covered1615 : Covered 1615 := addRow covered1614 count43 1601

theorem covered1616 : Covered 1616 := addRow covered1615 count331 1549

theorem covered1617 : Covered 1617 := addRow covered1616 count337 1549

theorem covered1618 : Covered 1618 := addRow covered1617 count73 1597

theorem covered1619 : Covered 1619 := addRow covered1618 count37 1607

theorem covered1620 : Covered 1620 := addRow covered1619 count331 1553

theorem covered1621 : Covered 1621 := addRow covered1620 count181 1579

theorem covered1622 : Covered 1622 := addRow covered1621 count73 1601

theorem covered1623 : Covered 1623 := addRow covered1622 count1049 1447

theorem covered1624 : Covered 1624 := addRow covered1623 count31 1613

theorem covered1625 : Covered 1625 := addRow covered1624 count2017 1319

theorem covered1626 : Covered 1626 := addRow covered1625 count67 1607

theorem covered1627 : Covered 1627 := addRow covered1626 count43 1613

theorem covered1628 : Covered 1628 := addRow covered1627 count227 1579

theorem covered1629 : Covered 1629 := addRow covered1628 count577 1523

theorem covered1630 : Covered 1630 := addRow covered1629 count23 1621

theorem covered1631 : Covered 1631 := addRow covered1630 count37 1619

theorem covered1632 : Covered 1632 := addRow covered1631 count313 1567

theorem covered1633 : Covered 1633 := addRow covered1632 count317 1567

theorem covered1634 : Covered 1634 := addRow covered1633 count17 1627

theorem covered1635 : Covered 1635 := addRow covered1634 count163 1597

theorem covered1636 : Covered 1636 := addRow covered1635 count313 1571

theorem covered1637 : Covered 1637 := addRow covered1636 count29 1627

theorem covered1638 : Covered 1638 := addRow covered1637 count257 1583

theorem covered1639 : Covered 1639 := addRow covered1638 count719 1511

theorem covered1640 : Covered 1640 := addRow covered1639 count137 1607

theorem covered1641 : Covered 1641 := addRow covered1640 count7 1637

theorem covered1642 : Covered 1642 := addRow covered1641 count47 1627

theorem covered1643 : Covered 1643 := addRow covered1642 count79 1621

theorem covered1644 : Covered 1644 := addRow covered1643 count389 1567

theorem covered1645 : Covered 1645 := addRow covered1644 count19 1637

theorem covered1646 : Covered 1646 := addRow covered1645 count379 1571

theorem covered1647 : Covered 1647 := addRow covered1646 count229 1597

theorem covered1648 : Covered 1648 := addRow covered1647 count73 1627

theorem covered1649 : Covered 1649 := addRow covered1648 count37 1637

theorem covered1650 : Covered 1650 := addRow covered1649 count331 1583

theorem covered1651 : Covered 1651 := addRow covered1650 count659 1531

theorem covered1652 : Covered 1652 := addRow covered1651 count233 1601

theorem covered1653 : Covered 1653 := addRow covered1652 count199 1607

theorem covered1654 : Covered 1654 := addRow covered1653 count197 1609

theorem covered1655 : Covered 1655 := addRow covered1654 count139 1621

theorem covered1656 : Covered 1656 := addRow covered1655 count227 1607

theorem covered1657 : Covered 1657 := addRow covered1656 count193 1613

theorem covered1658 : Covered 1658 := addRow covered1657 count233 1607

theorem covered1659 : Covered 1659 := addRow covered1658 count541 1559

theorem covered1660 : Covered 1660 := addRow covered1659 count1289 1451

theorem covered1661 : Covered 1661 := addRow covered1660 count647 1543

theorem covered1662 : Covered 1662 := addRow covered1661 count227 1613

theorem covered1663 : Covered 1663 := addRow covered1662 count13 1657

theorem covered1664 : Covered 1664 := addRow covered1663 count17 1657

theorem covered1665 : Covered 1665 := addRow covered1664 count107 1637

theorem covered1666 : Covered 1666 := addRow covered1665 count277 1607

theorem covered1667 : Covered 1667 := addRow covered1666 count7 1663

theorem covered1668 : Covered 1668 := addRow covered1667 count11 1663

theorem covered1669 : Covered 1669 := addRow covered1668 count3 1667

theorem covered1670 : Covered 1670 := addRow covered1669 count307 1607

theorem covered1671 : Covered 1671 := addRow covered1670 count7 1667

theorem covered1672 : Covered 1672 := addRow covered1671 count5 1669

theorem covered1673 : Covered 1673 := addRow covered1672 count199 1627

theorem covered1674 : Covered 1674 := addRow covered1673 count631 1559

theorem covered1675 : Covered 1675 := addRow covered1674 count37 1663

theorem covered1676 : Covered 1676 := addRow covered1675 count677 1553

theorem covered1677 : Covered 1677 := addRow covered1676 count263 1621

theorem covered1678 : Covered 1678 := addRow covered1677 count347 1609

theorem covered1679 : Covered 1679 := addRow covered1678 count541 1579

theorem covered1680 : Covered 1680 := addRow covered1679 count31 1669

theorem covered1681 : Covered 1681 := addRow covered1680 count337 1613

theorem covered1682 : Covered 1682 := addRow covered1681 count197 1637

theorem covered1683 : Covered 1683 := addRow covered1682 count293 1621

theorem covered1684 : Covered 1684 := addRow covered1683 count103 1657

theorem covered1685 : Covered 1685 := addRow covered1684 count619 1571

theorem covered1686 : Covered 1686 := addRow covered1685 count331 1619

theorem covered1687 : Covered 1687 := addRow covered1686 count337 1619

theorem covered1688 : Covered 1688 := addRow covered1687 count97 1663

theorem covered1689 : Covered 1689 := addRow covered1688 count1151 1499

theorem covered1690 : Covered 1690 := addRow covered1689 count1543 1447

theorem covered1691 : Covered 1691 := addRow covered1690 count421 1609

theorem covered1692 : Covered 1692 := addRow covered1691 count149 1657

theorem covered1693 : Covered 1693 := addRow covered1692 count503 1597

theorem covered1694 : Covered 1694 := addRow covered1693 count157 1657

theorem covered1695 : Covered 1695 := addRow covered1694 count641 1579

theorem covered1696 : Covered 1696 := addRow covered1695 count277 1637

theorem covered1697 : Covered 1697 := addRow covered1696 count7 1693

theorem covered1698 : Covered 1698 := addRow covered1697 count907 1543

theorem covered1699 : Covered 1699 := addRow covered1698 count3 1697

theorem covered1700 : Covered 1700 := addRow covered1699 count1327 1483

theorem covered1701 : Covered 1701 := addRow covered1700 count139 1667

theorem covered1702 : Covered 1702 := addRow covered1701 count137 1669

theorem covered1703 : Covered 1703 := addRow covered1702 count491 1609

theorem covered1704 : Covered 1704 := addRow covered1703 count587 1597

theorem covered1705 : Covered 1705 := addRow covered1704 count223 1657

theorem covered1706 : Covered 1706 := addRow covered1705 count157 1669

theorem covered1707 : Covered 1707 := addRow covered1706 count173 1667

theorem covered1708 : Covered 1708 := addRow covered1707 count937 1549

theorem covered1709 : Covered 1709 := addRow covered1708 count541 1609

theorem covered1710 : Covered 1710 := addRow covered1709 count877 1559

theorem covered1711 : Covered 1711 := addRow covered1710 count223 1663

theorem covered1712 : Covered 1712 := addRow covered1711 count47 1697

theorem covered1713 : Covered 1713 := addRow covered1712 count479 1621

theorem covered1714 : Covered 1714 := addRow covered1713 count1543 1471

theorem covered1715 : Covered 1715 := addRow covered1714 count619 1601

theorem covered1716 : Covered 1716 := addRow covered1715 count211 1669

theorem covered1717 : Covered 1717 := addRow covered1716 count61 1699

theorem covered1718 : Covered 1718 := addRow covered1717 count571 1613

theorem covered1719 : Covered 1719 := addRow covered1718 count293 1657

theorem covered1720 : Covered 1720 := addRow covered1719 count653 1601

theorem covered1721 : Covered 1721 := addRow covered1720 count659 1601

theorem covered1722 : Covered 1722 := addRow covered1721 count1217 1523

theorem covered1723 : Covered 1723 := addRow covered1722 count113 1693

theorem covered1724 : Covered 1724 := addRow covered1723 count563 1621

theorem covered1725 : Covered 1725 := addRow covered1724 count293 1663

theorem covered1726 : Covered 1726 := addRow covered1725 count109 1697

theorem covered1727 : Covered 1727 := addRow covered1726 count107 1699

theorem covered1728 : Covered 1728 := addRow covered1727 count283 1667

theorem covered1729 : Covered 1729 := addRow covered1728 count281 1669

theorem covered1730 : Covered 1730 := addRow covered1729 count23 1721

theorem covered1731 : Covered 1731 := addRow covered1730 count373 1657

theorem covered1732 : Covered 1732 := addRow covered1731 count2539 1361

theorem covered1733 : Covered 1733 := addRow covered1732 count613 1621

theorem covered1734 : Covered 1734 := addRow covered1733 count97 1709

theorem covered1735 : Covered 1735 := addRow covered1734 count37 1723

theorem covered1736 : Covered 1736 := addRow covered1735 count191 1693

theorem covered1737 : Covered 1737 := addRow covered1736 count193 1693

theorem covered1738 : Covered 1738 := addRow covered1737 count11 1733

theorem covered1739 : Covered 1739 := addRow covered1738 count941 1579

theorem covered1740 : Covered 1740 := addRow covered1739 count1117 1553

theorem covered1741 : Covered 1741 := addRow covered1740 count131 1709

theorem covered1742 : Covered 1742 := addRow covered1741 count937 1583

theorem covered1743 : Covered 1743 := addRow covered1742 count3 1741

theorem covered1744 : Covered 1744 := addRow covered1743 count853 1597

theorem covered1745 : Covered 1745 := addRow covered1744 count593 1637

theorem covered1746 : Covered 1746 := addRow covered1745 count83 1723

theorem covered1747 : Covered 1747 := addRow covered1746 count397 1669

theorem covered1748 : Covered 1748 := addRow covered1747 count257 1693

theorem covered1749 : Covered 1749 := addRow covered1748 count19 1741

theorem covered1750 : Covered 1750 := addRow covered1749 count103 1723

theorem covered1751 : Covered 1751 := addRow covered1750 count113 1721

theorem covered1752 : Covered 1752 := addRow covered1751 count431 1669

theorem covered1753 : Covered 1753 := addRow covered1752 count13 1747

theorem covered1754 : Covered 1754 := addRow covered1753 count73 1733

theorem covered1755 : Covered 1755 := addRow covered1754 count1423 1531

theorem covered1756 : Covered 1756 := addRow covered1755 count487 1663

theorem covered1757 : Covered 1757 := addRow covered1756 count7 1753

theorem covered1758 : Covered 1758 := addRow covered1757 count919 1601

theorem covered1759 : Covered 1759 := addRow covered1758 count101 1733

theorem covered1760 : Covered 1760 := addRow covered1759 count157 1723

theorem covered1761 : Covered 1761 := addRow covered1760 count107 1733

theorem covered1762 : Covered 1762 := addRow covered1761 count73 1741

theorem covered1763 : Covered 1763 := addRow covered1762 count251 1709

theorem covered1764 : Covered 1764 := addRow covered1763 count59 1747

theorem covered1765 : Covered 1765 := addRow covered1764 count193 1721

theorem covered1766 : Covered 1766 := addRow covered1765 count67 1747

theorem covered1767 : Covered 1767 := addRow covered1766 count373 1693

theorem covered1768 : Covered 1768 := addRow covered1767 count571 1663

theorem covered1769 : Covered 1769 := addRow covered1768 count53 1753

theorem covered1770 : Covered 1770 := addRow covered1769 count563 1667

theorem covered1771 : Covered 1771 := addRow covered1770 count61 1753

theorem covered1772 : Covered 1772 := addRow covered1771 count227 1723

theorem covered1773 : Covered 1773 := addRow covered1772 count239 1721

theorem covered1774 : Covered 1774 := addRow covered1773 count47 1759

theorem covered1775 : Covered 1775 := addRow covered1774 count139 1741

theorem covered1776 : Covered 1776 := addRow covered1775 count859 1627

theorem covered1777 : Covered 1777 := addRow covered1776 count659 1657

theorem covered1778 : Covered 1778 := addRow covered1777 count67 1759

theorem covered1779 : Covered 1779 := addRow covered1778 count1451 1549

theorem covered1780 : Covered 1780 := addRow covered1779 count137 1747

theorem covered1781 : Covered 1781 := addRow covered1780 count139 1747

theorem covered1782 : Covered 1782 := addRow covered1781 count227 1733

theorem covered1783 : Covered 1783 := addRow covered1782 count1013 1613

theorem covered1784 : Covered 1784 := addRow covered1783 count127 1753

theorem covered1785 : Covered 1785 := addRow covered1784 count131 1753

theorem covered1786 : Covered 1786 := addRow covered1785 count167 1747

theorem covered1787 : Covered 1787 := addRow covered1786 count29 1777

theorem covered1788 : Covered 1788 := addRow covered1787 count2099 1471

theorem covered1789 : Covered 1789 := addRow covered1788 count37 1777

theorem covered1790 : Covered 1790 := addRow covered1789 count127 1759

theorem covered1791 : Covered 1791 := addRow covered1790 count1283 1583

theorem covered1792 : Covered 1792 := addRow covered1791 count23 1783

theorem covered1793 : Covered 1793 := addRow covered1792 count491 1699

theorem covered1794 : Covered 1794 := addRow covered1793 count31 1783

theorem covered1795 : Covered 1795 := addRow covered1794 count19 1787

theorem covered1796 : Covered 1796 := addRow covered1795 count17 1789

theorem covered1797 : Covered 1797 := addRow covered1796 count43 1783

theorem covered1798 : Covered 1798 := addRow covered1797 count197 1753

theorem covered1799 : Covered 1799 := addRow covered1798 count557 1697

theorem covered1800 : Covered 1800 := addRow covered1799 count563 1697

theorem covered1801 : Covered 1801 := addRow covered1800 count37 1789

theorem covered1802 : Covered 1802 := addRow covered1801 count47 1787

theorem covered1803 : Covered 1803 := addRow covered1802 count53 1787

theorem covered1804 : Covered 1804 := addRow covered1803 count5 1801

theorem covered1805 : Covered 1805 := addRow covered1804 count107 1777

theorem covered1806 : Covered 1806 := addRow covered1805 count109 1777

theorem covered1807 : Covered 1807 := addRow covered1806 count13 1801

theorem covered1808 : Covered 1808 := addRow covered1807 count97 1783

theorem covered1809 : Covered 1809 := addRow covered1808 count101 1783

theorem covered1810 : Covered 1810 := addRow covered1809 count103 1783

theorem covered1811 : Covered 1811 := addRow covered1810 count349 1741

theorem covered1812 : Covered 1812 := addRow covered1811 count97 1787

theorem covered1813 : Covered 1813 := addRow covered1812 count3 1811

theorem covered1814 : Covered 1814 := addRow covered1813 count97 1789

theorem covered1815 : Covered 1815 := addRow covered1814 count131 1783

theorem covered1816 : Covered 1816 := addRow covered1815 count379 1741

theorem covered1817 : Covered 1817 := addRow covered1816 count173 1777

theorem covered1818 : Covered 1818 := addRow covered1817 count127 1787

theorem covered1819 : Covered 1819 := addRow covered1818 count2237 1487

theorem covered1820 : Covered 1820 := addRow covered1819 count23 1811

theorem covered1821 : Covered 1821 := addRow covered1820 count29 1811

theorem covered1822 : Covered 1822 := addRow covered1821 count167 1783

theorem covered1823 : Covered 1823 := addRow covered1822 count79 1801

theorem covered1824 : Covered 1824 := addRow covered1823 count83 1801

theorem covered1825 : Covered 1825 := addRow covered1824 count3 1823

theorem covered1826 : Covered 1826 := addRow covered1825 count331 1759

theorem covered1827 : Covered 1827 := addRow covered1826 count173 1787

theorem covered1828 : Covered 1828 := addRow covered1827 count11 1823

theorem covered1829 : Covered 1829 := addRow covered1828 count1783 1553

theorem covered1830 : Covered 1830 := addRow covered1829 count17 1823

theorem covered1831 : Covered 1831 := addRow covered1830 count113 1801

theorem covered1832 : Covered 1832 := addRow covered1831 count73 1811

theorem covered1833 : Covered 1833 := addRow covered1832 count3 1831

theorem covered1834 : Covered 1834 := addRow covered1833 count1669 1571

theorem covered1835 : Covered 1835 := addRow covered1834 count557 1733

theorem covered1836 : Covered 1836 := addRow covered1835 count149 1801

theorem covered1837 : Covered 1837 := addRow covered1836 count787 1699

theorem covered1838 : Covered 1838 := addRow covered1837 count103 1811

theorem covered1839 : Covered 1839 := addRow covered1838 count1493 1601

theorem covered1840 : Covered 1840 := addRow covered1839 count487 1747

theorem covered1841 : Covered 1841 := addRow covered1840 count61 1823

theorem covered1842 : Covered 1842 := addRow covered1841 count241 1789

theorem covered1843 : Covered 1843 := addRow covered1842 count1487 1607

theorem covered1844 : Covered 1844 := addRow covered1843 count283 1783

theorem covered1845 : Covered 1845 := addRow covered1844 count139 1811

theorem covered1846 : Covered 1846 := addRow covered1845 count149 1811

theorem covered1847 : Covered 1847 := addRow covered1846 count53 1831

theorem covered1848 : Covered 1848 := addRow covered1847 count277 1789

theorem covered1849 : Covered 1849 := addRow covered1848 count317 1783

theorem covered1850 : Covered 1850 := addRow covered1849 count643 1733

theorem covered1851 : Covered 1851 := addRow covered1850 count229 1801

theorem covered1852 : Covered 1852 := addRow covered1851 count313 1787

theorem covered1853 : Covered 1853 := addRow covered1852 count311 1789

theorem covered1854 : Covered 1854 := addRow covered1853 count83 1831

theorem covered1855 : Covered 1855 := addRow covered1854 count929 1697

theorem covered1856 : Covered 1856 := addRow covered1855 count137 1823

theorem covered1857 : Covered 1857 := addRow covered1856 count2339 1511

theorem covered1858 : Covered 1858 := addRow covered1857 count977 1693

theorem covered1859 : Covered 1859 := addRow covered1858 count37 1847

theorem covered1860 : Covered 1860 := addRow covered1859 count773 1723

theorem covered1861 : Covered 1861 := addRow covered1860 count557 1759

theorem covered1862 : Covered 1862 := addRow covered1861 count233 1811

theorem covered1863 : Covered 1863 := addRow covered1862 count443 1777

theorem covered1864 : Covered 1864 := addRow covered1863 count1597 1613

theorem covered1865 : Covered 1865 := addRow covered1864 count397 1787

theorem covered1866 : Covered 1866 := addRow covered1865 count67 1847

theorem covered1867 : Covered 1867 := addRow covered1866 count997 1699

theorem covered1868 : Covered 1868 := addRow covered1867 count401 1789

theorem covered1869 : Covered 1869 := addRow covered1868 count19 1861

theorem covered1870 : Covered 1870 := addRow covered1869 count23 1861

theorem covered1871 : Covered 1871 := addRow covered1870 count349 1801

theorem covered1872 : Covered 1872 := addRow covered1871 count431 1789

theorem covered1873 : Covered 1873 := addRow covered1872 count13 1867

theorem covered1874 : Covered 1874 := addRow covered1873 count17 1867

theorem covered1875 : Covered 1875 := addRow covered1874 count19 1867

theorem covered1876 : Covered 1876 := addRow covered1875 count109 1847

theorem covered1877 : Covered 1877 := addRow covered1876 count7 1873

theorem covered1878 : Covered 1878 := addRow covered1877 count11 1873

theorem covered1879 : Covered 1879 := addRow covered1878 count3 1877

theorem covered1880 : Covered 1880 := addRow covered1879 count853 1733

theorem covered1881 : Covered 1881 := addRow covered1880 count7 1877

theorem covered1882 : Covered 1882 := addRow covered1881 count5 1879

theorem covered1883 : Covered 1883 := addRow covered1882 count7 1879

theorem covered1884 : Covered 1884 := addRow covered1883 count691 1759

theorem covered1885 : Covered 1885 := addRow covered1884 count43 1871

theorem covered1886 : Covered 1886 := addRow covered1885 count41 1873

theorem covered1887 : Covered 1887 := addRow covered1886 count1889 1597

theorem covered1888 : Covered 1888 := addRow covered1887 count269 1831

theorem covered1889 : Covered 1889 := addRow covered1888 count37 1877

theorem covered1890 : Covered 1890 := addRow covered1889 count83 1867

theorem covered1891 : Covered 1891 := addRow covered1890 count89 1867

theorem covered1892 : Covered 1892 := addRow covered1891 count197 1847

theorem covered1893 : Covered 1893 := addRow covered1892 count79 1871

theorem covered1894 : Covered 1894 := addRow covered1893 count761 1759

theorem covered1895 : Covered 1895 := addRow covered1894 count89 1871

theorem covered1896 : Covered 1896 := addRow covered1895 count83 1873

theorem covered1897 : Covered 1897 := addRow covered1896 count443 1811

theorem covered1898 : Covered 1898 := addRow covered1897 count73 1877

theorem covered1899 : Covered 1899 := addRow covered1898 count71 1879

theorem covered1900 : Covered 1900 := addRow covered1899 count83 1877

theorem covered1901 : Covered 1901 := addRow covered1900 count397 1823

theorem covered1902 : Covered 1902 := addRow covered1901 count353 1831

theorem covered1903 : Covered 1903 := addRow covered1902 count359 1831

theorem covered1904 : Covered 1904 := addRow covered1903 count661 1783

theorem covered1905 : Covered 1905 := addRow covered1904 count163 1867

theorem covered1906 : Covered 1906 := addRow covered1905 count431 1823

theorem covered1907 : Covered 1907 := addRow covered1906 count13 1901

theorem covered1908 : Covered 1908 := addRow covered1907 count67 1889

theorem covered1909 : Covered 1909 := addRow covered1908 count71 1889

theorem covered1910 : Covered 1910 := addRow covered1909 count157 1873

theorem covered1911 : Covered 1911 := addRow covered1910 count7 1907

theorem covered1912 : Covered 1912 := addRow covered1911 count1063 1733

theorem covered1913 : Covered 1913 := addRow covered1912 count199 1867

theorem covered1914 : Covered 1914 := addRow covered1913 count467 1823

theorem covered1915 : Covered 1915 := addRow covered1914 count151 1879

theorem covered1916 : Covered 1916 := addRow covered1915 count167 1877

theorem covered1917 : Covered 1917 := addRow covered1916 count193 1873

theorem covered1918 : Covered 1918 := addRow covered1917 count59 1901

theorem covered1919 : Covered 1919 := addRow covered1918 count593 1811

theorem covered1920 : Covered 1920 := addRow covered1919 count991 1753

theorem covered1921 : Covered 1921 := addRow covered1920 count43 1907

theorem covered1922 : Covered 1922 := addRow covered1921 count227 1873

theorem covered1923 : Covered 1923 := addRow covered1922 count53 1907

theorem covered1924 : Covered 1924 := addRow covered1923 count1453 1693

theorem covered1925 : Covered 1925 := addRow covered1924 count37 1913

theorem covered1926 : Covered 1926 := addRow covered1925 count211 1879

theorem covered1927 : Covered 1927 := addRow covered1926 count43 1913

theorem covered1928 : Covered 1928 := addRow covered1927 count47 1913

theorem covered1929 : Covered 1929 := addRow covered1928 count719 1801

theorem covered1930 : Covered 1930 := addRow covered1929 count1669 1667

theorem covered1931 : Covered 1931 := addRow covered1930 count1213 1733

theorem covered1932 : Covered 1932 := addRow covered1931 count241 1879

theorem covered1933 : Covered 1933 := addRow covered1932 count317 1867

theorem covered1934 : Covered 1934 := addRow covered1933 count919 1777

theorem covered1935 : Covered 1935 := addRow covered1934 count373 1861

theorem covered1936 : Covered 1936 := addRow covered1935 count211 1889

theorem covered1937 : Covered 1937 := addRow covered1936 count271 1879

theorem covered1938 : Covered 1938 := addRow covered1937 count353 1867

theorem covered1939 : Covered 1939 := addRow covered1938 count19 1931

theorem covered1940 : Covered 1940 := addRow covered1939 count17 1933

theorem covered1941 : Covered 1941 := addRow covered1940 count29 1931

theorem covered1942 : Covered 1942 := addRow covered1941 count23 1933

theorem covered1943 : Covered 1943 := addRow covered1942 count311 1879

theorem covered1944 : Covered 1944 := addRow covered1943 count907 1789

theorem covered1945 : Covered 1945 := addRow covered1944 count131 1913

theorem covered1946 : Covered 1946 := addRow covered1945 count1117 1759

theorem covered1947 : Covered 1947 := addRow covered1946 count199 1901

theorem covered1948 : Covered 1948 := addRow covered1947 count353 1877

theorem covered1949 : Covered 1949 := addRow covered1948 count557 1847

theorem covered1950 : Covered 1950 := addRow covered1949 count1201 1753

theorem covered1951 : Covered 1951 := addRow covered1950 count193 1907

theorem covered1952 : Covered 1952 := addRow covered1951 count419 1871

theorem covered1953 : Covered 1953 := addRow covered1952 count7 1949

theorem covered1954 : Covered 1954 := addRow covered1953 count5 1951

theorem covered1955 : Covered 1955 := addRow covered1954 count1907 1663

theorem covered1956 : Covered 1956 := addRow covered1955 count331 1889

theorem covered1957 : Covered 1957 := addRow covered1956 count397 1879

theorem covered1958 : Covered 1958 := addRow covered1957 count97 1933

theorem covered1959 : Covered 1959 := addRow covered1958 count443 1873

theorem covered1960 : Covered 1960 := addRow covered1959 count859 1811

theorem covered1961 : Covered 1961 := addRow covered1960 count113 1931

theorem covered1962 : Covered 1962 := addRow covered1961 count283 1901

theorem covered1963 : Covered 1963 := addRow covered1962 count443 1877

theorem covered1964 : Covered 1964 := addRow covered1963 count509 1867

theorem covered1965 : Covered 1965 := addRow covered1964 count2029 1657

theorem covered1966 : Covered 1966 := addRow covered1965 count277 1907

theorem covered1967 : Covered 1967 := addRow covered1966 count827 1823

theorem covered1968 : Covered 1968 := addRow covered1967 count283 1907

theorem covered1969 : Covered 1969 := addRow covered1968 count503 1873

theorem covered1970 : Covered 1970 := addRow covered1969 count157 1933

theorem covered1971 : Covered 1971 := addRow covered1970 count271 1913

theorem covered1972 : Covered 1972 := addRow covered1971 count167 1933

theorem covered1973 : Covered 1973 := addRow covered1972 count79 1951

theorem covered1974 : Covered 1974 := addRow covered1973 count1523 1733

theorem covered1975 : Covered 1975 := addRow covered1974 count1163 1783

theorem covered1976 : Covered 1976 := addRow covered1975 count307 1913

theorem covered1977 : Covered 1977 := addRow covered1976 count839 1831

theorem covered1978 : Covered 1978 := addRow covered1977 count353 1907

theorem covered1979 : Covered 1979 := addRow covered1978 count317 1913

theorem covered1980 : Covered 1980 := addRow covered1979 count1237 1777

theorem covered1981 : Covered 1981 := addRow covered1980 count557 1879

theorem covered1982 : Covered 1982 := addRow covered1981 count347 1913

theorem covered1983 : Covered 1983 := addRow covered1982 count383 1907

theorem covered1984 : Covered 1984 := addRow covered1983 count571 1879

theorem covered1985 : Covered 1985 := addRow covered1984 count139 1951

theorem covered1986 : Covered 1986 := addRow covered1985 count149 1951

theorem covered1987 : Covered 1987 := addRow covered1986 count251 1933

theorem covered1988 : Covered 1988 := addRow covered1987 count257 1933

theorem covered1989 : Covered 1989 := addRow covered1988 count1451 1759

theorem covered1990 : Covered 1990 := addRow covered1989 count547 1889

theorem covered1991 : Covered 1991 := addRow covered1990 count619 1877

theorem covered1992 : Covered 1992 := addRow covered1991 count617 1879

theorem covered1993 : Covered 1993 := addRow covered1992 count71 1973

theorem covered1994 : Covered 1994 := addRow covered1993 count643 1877

theorem covered1995 : Covered 1995 := addRow covered1994 count641 1879

theorem covered1996 : Covered 1996 := addRow covered1995 count653 1877

theorem covered1997 : Covered 1997 := addRow covered1996 count199 1951

theorem covered1998 : Covered 1998 := addRow covered1997 count1777 1723

theorem covered1999 : Covered 1999 := addRow covered1998 count1213 1801

theorem covered2000 : Covered 2000 := addRow covered1999 count331 1933

theorem covered2001 : Covered 2001 := addRow covered2000 count43 1987

theorem covered2002 : Covered 2002 := addRow covered2001 count233 1951

theorem covered2003 : Covered 2003 := addRow covered2002 count239 1951

theorem covered2004 : Covered 2004 := addRow covered2003 count127 1973

theorem covered2005 : Covered 2005 := addRow covered2004 count37 1993

theorem covered2006 : Covered 2006 := addRow covered2005 count1367 1787

theorem covered2007 : Covered 2007 := addRow covered2006 count271 1949

theorem covered2008 : Covered 2008 := addRow covered2007 count269 1951

theorem covered2009 : Covered 2009 := addRow covered2008 count79 1987

theorem covered2010 : Covered 2010 := addRow covered2009 count31 1999

theorem covered2011 : Covered 2011 := addRow covered2010 count1123 1823

theorem covered2012 : Covered 2012 := addRow covered2011 count47 1997

theorem covered2013 : Covered 2013 := addRow covered2012 count311 1949

theorem covered2014 : Covered 2014 := addRow covered2013 count73 1993

theorem covered2015 : Covered 2015 := addRow covered2014 count619 1901

theorem covered2016 : Covered 2016 := addRow covered2015 count41 2003

theorem covered2017 : Covered 2017 := addRow covered2016 count113 1987

theorem covered2018 : Covered 2018 := addRow covered2017 count67 1999

theorem covered2019 : Covered 2019 := addRow covered2018 count19 2011

theorem covered2020 : Covered 2020 := addRow covered2019 count211 1973

theorem covered2021 : Covered 2021 := addRow covered2020 count107 1993

theorem covered2022 : Covered 2022 := addRow covered2021 count367 1949

theorem covered2023 : Covered 2023 := addRow covered2022 count13 2017

theorem covered2024 : Covered 2024 := addRow covered2023 count103 1997

theorem covered2025 : Covered 2025 := addRow covered2024 count101 1999

theorem covered2026 : Covered 2026 := addRow covered2025 count211 1979

theorem covered2027 : Covered 2027 := addRow covered2026 count863 1877

theorem covered2028 : Covered 2028 := addRow covered2027 count97 2003

theorem covered2029 : Covered 2029 := addRow covered2028 count3 2027

theorem covered2030 : Covered 2030 := addRow covered2029 count157 1993

theorem covered2031 : Covered 2031 := addRow covered2030 count887 1877

theorem covered2032 : Covered 2032 := addRow covered2031 count197 1987

theorem covered2033 : Covered 2033 := addRow covered2032 count79 2011

theorem covered2034 : Covered 2034 := addRow covered2033 count17 2027

theorem covered2035 : Covered 2035 := addRow covered2034 count89 2011

theorem covered2036 : Covered 2036 := addRow covered2035 count191 1993

theorem covered2037 : Covered 2037 := addRow covered2036 count769 1901

theorem covered2038 : Covered 2038 := addRow covered2037 count73 2017

theorem covered2039 : Covered 2039 := addRow covered2038 count281 1979

theorem covered2040 : Covered 2040 := addRow covered2039 count83 2017

theorem covered2041 : Covered 2041 := addRow covered2040 count37 2029

theorem covered2042 : Covered 2042 := addRow covered2041 count5 2039

theorem covered2043 : Covered 2043 := addRow covered2042 count311 1979

theorem covered2044 : Covered 2044 := addRow covered2043 count103 2017

theorem covered2045 : Covered 2045 := addRow covered2044 count139 2011

theorem covered2046 : Covered 2046 := addRow covered2045 count241 1993

theorem covered2047 : Covered 2047 := addRow covered2046 count61 2029

theorem covered2048 : Covered 2048 := addRow covered2047 count73 2027

theorem covered2049 : Covered 2049 := addRow covered2048 count71 2029

theorem covered2050 : Covered 2050 := addRow covered2049 count547 1949

theorem covered2051 : Covered 2051 := addRow covered2050 count173 2011

theorem covered2052 : Covered 2052 := addRow covered2051 count179 2011

theorem covered2053 : Covered 2053 := addRow covered2052 count263 1997

theorem covered2054 : Covered 2054 := addRow covered2053 count283 1993

theorem covered2055 : Covered 2055 := addRow covered2054 count569 1951

theorem covered2056 : Covered 2056 := addRow covered2055 count167 2017

theorem covered2057 : Covered 2057 := addRow covered2056 count61 2039

theorem covered2058 : Covered 2058 := addRow covered2057 count257 2003

theorem covered2059 : Covered 2059 := addRow covered2058 count13 2053

theorem covered2060 : Covered 2060 := addRow covered2059 count1117 1873

theorem covered2061 : Covered 2061 := addRow covered2060 count1307 1847

theorem covered2062 : Covered 2062 := addRow covered2061 count739 1931

theorem covered2063 : Covered 2063 := addRow covered2062 count463 1973

theorem covered2064 : Covered 2064 := addRow covered2063 count157 2027

theorem covered2065 : Covered 2065 := addRow covered2064 count3 2063

theorem covered2066 : Covered 2066 := addRow covered2065 count883 1913

theorem covered2067 : Covered 2067 := addRow covered2066 count457 1979

theorem covered2068 : Covered 2068 := addRow covered2067 count47 2053

theorem covered2069 : Covered 2069 := addRow covered2068 count317 2003

theorem covered2070 : Covered 2070 := addRow covered2069 count1409 1847

theorem covered2071 : Covered 2071 := addRow covered2070 count193 2027

theorem covered2072 : Covered 2072 := addRow covered2071 count67 2053

theorem covered2073 : Covered 2073 := addRow covered2072 count1277 1867

theorem covered2074 : Covered 2074 := addRow covered2073 count449 1987

theorem covered2075 : Covered 2075 := addRow covered2074 count37 2063

theorem covered2076 : Covered 2076 := addRow covered2075 count227 2027

theorem covered2077 : Covered 2077 := addRow covered2076 count373 2003

theorem covered2078 : Covered 2078 := addRow covered2077 count97 2053

theorem covered2079 : Covered 2079 := addRow covered2078 count443 1993

theorem covered2080 : Covered 2080 := addRow covered2079 count31 2069

theorem covered2081 : Covered 2081 := addRow covered2080 count181 2039

theorem covered2082 : Covered 2082 := addRow covered2081 count191 2039

theorem covered2083 : Covered 2083 := addRow covered2082 count263 2027

theorem covered2084 : Covered 2084 := addRow covered2083 count509 1987

theorem covered2085 : Covered 2085 := addRow covered2084 count131 2053

theorem covered2086 : Covered 2086 := addRow covered2085 count137 2053

theorem covered2087 : Covered 2087 := addRow covered2086 count7 2083

theorem covered2088 : Covered 2088 := addRow covered2087 count3637 1579

theorem covered2089 : Covered 2089 := addRow covered2088 count3 2087

theorem covered2090 : Covered 2090 := addRow covered2089 count17 2083

theorem covered2091 : Covered 2091 := addRow covered2090 count1097 1907

theorem covered2092 : Covered 2092 := addRow covered2091 count167 2053

theorem covered2093 : Covered 2093 := addRow covered2092 count13 2087

theorem covered2094 : Covered 2094 := addRow covered2093 count11 2089

theorem covered2095 : Covered 2095 := addRow covered2094 count37 2083

theorem covered2096 : Covered 2096 := addRow covered2095 count439 2011

theorem covered2097 : Covered 2097 := addRow covered2096 count349 2027

theorem covered2098 : Covered 2098 := addRow covered2097 count277 2039

theorem covered2099 : Covered 2099 := addRow covered2098 count281 2039

theorem covered2100 : Covered 2100 := addRow covered2099 count31 2089

theorem covered2101 : Covered 2101 := addRow covered2100 count223 2053

theorem covered2102 : Covered 2102 := addRow covered2101 count67 2083

theorem covered2103 : Covered 2103 := addRow covered2102 count1013 1933

theorem covered2104 : Covered 2104 := addRow covered2103 count691 1979

theorem covered2105 : Covered 2105 := addRow covered2104 count151 2069

theorem covered2106 : Covered 2106 := addRow covered2105 count191 2063

theorem covered2107 : Covered 2107 := addRow covered2106 count61 2089

theorem covered2108 : Covered 2108 := addRow covered2107 count103 2081

theorem covered2109 : Covered 2109 := addRow covered2108 count101 2083

theorem covered2110 : Covered 2110 := addRow covered2109 count109 2081

theorem covered2111 : Covered 2111 := addRow covered2110 count107 2083

theorem covered2112 : Covered 2112 := addRow covered2111 count97 2087

theorem covered2113 : Covered 2113 := addRow covered2112 count503 2017

theorem covered2114 : Covered 2114 := addRow covered2113 count103 2087

theorem covered2115 : Covered 2115 := addRow covered2114 count101 2089

theorem covered2116 : Covered 2116 := addRow covered2115 count137 2083

theorem covered2117 : Covered 2117 := addRow covered2116 count7 2113

theorem covered2118 : Covered 2118 := addRow covered2117 count257 2063

theorem covered2119 : Covered 2119 := addRow covered2118 count151 2083

theorem covered2120 : Covered 2120 := addRow covered2119 count467 2029

theorem covered2121 : Covered 2121 := addRow covered2120 count131 2089

theorem covered2122 : Covered 2122 := addRow covered2121 count179 2081

theorem covered2123 : Covered 2123 := addRow covered2122 count251 2069

theorem covered2124 : Covered 2124 := addRow covered2123 count1297 1913

theorem covered2125 : Covered 2125 := addRow covered2124 count37 2113

theorem covered2126 : Covered 2126 := addRow covered2125 count167 2087

theorem covered2127 : Covered 2127 := addRow covered2126 count173 2087

theorem covered2128 : Covered 2128 := addRow covered2127 count313 2063

theorem covered2129 : Covered 2129 := addRow covered2128 count383 2053

theorem covered2130 : Covered 2130 := addRow covered2129 count823 1987

theorem covered2131 : Covered 2131 := addRow covered2130 count131 2099

theorem covered2132 : Covered 2132 := addRow covered2131 count73 2111

theorem covered2133 : Covered 2133 := addRow covered2132 count71 2113

theorem covered2134 : Covered 2134 := addRow covered2133 count233 2083

theorem covered2135 : Covered 2135 := addRow covered2134 count1439 1907

theorem covered2136 : Covered 2136 := addRow covered2135 count599 2027

theorem covered2137 : Covered 2137 := addRow covered2136 count229 2087

theorem covered2138 : Covered 2138 := addRow covered2137 count227 2089

theorem covered2139 : Covered 2139 := addRow covered2138 count19 2131

theorem covered2140 : Covered 2140 := addRow covered2139 count109 2111

theorem covered2141 : Covered 2141 := addRow covered2140 count107 2113

theorem covered2142 : Covered 2142 := addRow covered2141 count191 2099

theorem covered2143 : Covered 2143 := addRow covered2142 count13 2137

theorem covered2144 : Covered 2144 := addRow covered2143 count467 2053

theorem covered2145 : Covered 2145 := addRow covered2144 count293 2083

theorem covered2146 : Covered 2146 := addRow covered2145 count149 2111

theorem covered2147 : Covered 2147 := addRow covered2146 count7 2143

theorem covered2148 : Covered 2148 := addRow covered2147 count59 2131

theorem covered2149 : Covered 2149 := addRow covered2148 count151 2113

theorem covered2150 : Covered 2150 := addRow covered2149 count877 1999

theorem covered2151 : Covered 2151 := addRow covered2150 count163 2113

theorem covered2152 : Covered 2152 := addRow covered2151 count47 2137

theorem covered2153 : Covered 2153 := addRow covered2152 count53 2137

theorem covered2154 : Covered 2154 := addRow covered2153 count353 2083

theorem covered2155 : Covered 2155 := addRow covered2154 count43 2141

theorem covered2156 : Covered 2156 := addRow covered2155 count41 2143

theorem covered2157 : Covered 2157 := addRow covered2156 count349 2087

theorem covered2158 : Covered 2158 := addRow covered2157 count47 2143

theorem covered2159 : Covered 2159 := addRow covered2158 count941 1999

theorem covered2160 : Covered 2160 := addRow covered2159 count83 2137

theorem covered2161 : Covered 2161 := addRow covered2160 count131 2129

theorem covered2162 : Covered 2162 := addRow covered2161 count97 2137

theorem covered2163 : Covered 2163 := addRow covered2162 count79 2141

theorem covered2164 : Covered 2164 := addRow covered2163 count31 2153

theorem covered2165 : Covered 2165 := addRow covered2164 count37 2153

theorem covered2166 : Covered 2166 := addRow covered2165 count439 2081

theorem covered2167 : Covered 2167 := addRow covered2166 count337 2099

theorem covered2168 : Covered 2168 := addRow covered2167 count127 2137

theorem covered2169 : Covered 2169 := addRow covered2168 count263 2113

theorem covered2170 : Covered 2170 := addRow covered2169 count23 2161

theorem covered2171 : Covered 2171 := addRow covered2170 count29 2161

theorem covered2172 : Covered 2172 := addRow covered2171 count67 2153

theorem covered2173 : Covered 2173 := addRow covered2172 count293 2111

theorem covered2174 : Covered 2174 := addRow covered2173 count607 2063

theorem covered2175 : Covered 2175 := addRow covered2174 count929 2017

theorem covered2176 : Covered 2176 := addRow covered2175 count149 2141

theorem covered2177 : Covered 2177 := addRow covered2176 count397 2099

theorem covered2178 : Covered 2178 := addRow covered2177 count59 2161

theorem covered2179 : Covered 2179 := addRow covered2178 count101 2153

theorem covered2180 : Covered 2180 := addRow covered2179 count331 2113

theorem covered2181 : Covered 2181 := addRow covered2180 count107 2153

theorem covered2182 : Covered 2182 := addRow covered2181 count5 2179

theorem covered2183 : Covered 2183 := addRow covered2182 count173 2143

theorem covered2184 : Covered 2184 := addRow covered2183 count11 2179

theorem covered2185 : Covered 2185 := addRow covered2184 count569 2081

theorem covered2186 : Covered 2186 := addRow covered2185 count137 2153

theorem covered2187 : Covered 2187 := addRow covered2186 count373 2113

theorem covered2188 : Covered 2188 := addRow covered2187 count103 2161

theorem covered2189 : Covered 2189 := addRow covered2188 count239 2137

theorem covered2190 : Covered 2190 := addRow covered2189 count563 2087

theorem covered2191 : Covered 2191 := addRow covered2190 count163 2153

theorem covered2192 : Covered 2192 := addRow covered2191 count41 2179

theorem covered2193 : Covered 2193 := addRow covered2192 count733 2063

theorem covered2194 : Covered 2194 := addRow covered2193 count233 2143

theorem covered2195 : Covered 2195 := addRow covered2194 count613 2083

theorem covered2196 : Covered 2196 := addRow covered2195 count313 2131

theorem covered2197 : Covered 2197 := addRow covered2196 count263 2141

theorem covered2198 : Covered 2198 := addRow covered2197 count727 2069

theorem covered2199 : Covered 2199 := addRow covered2198 count1871 1913

theorem covered2200 : Covered 2200 := addRow covered2199 count307 2137

theorem covered2201 : Covered 2201 := addRow covered2200 count223 2153

theorem covered2202 : Covered 2202 := addRow covered2201 count313 2137

theorem covered2203 : Covered 2203 := addRow covered2202 count1223 2003

theorem covered2204 : Covered 2204 := addRow covered2203 count97 2179

theorem covered2205 : Covered 2205 := addRow covered2204 count293 2143

theorem covered2206 : Covered 2206 := addRow covered2205 count307 2143

theorem covered2207 : Covered 2207 := addRow covered2206 count251 2153

theorem covered2208 : Covered 2208 := addRow covered2207 count389 2131

theorem covered2209 : Covered 2209 := addRow covered2208 count359 2137

theorem covered2210 : Covered 2210 := addRow covered2209 count17 2203

theorem covered2211 : Covered 2211 := addRow covered2210 count1283 2003

theorem covered2212 : Covered 2212 := addRow covered2211 count137 2179

theorem covered2213 : Covered 2213 := addRow covered2212 count13 2207

theorem covered2214 : Covered 2214 := addRow covered2213 count31 2203

theorem covered2215 : Covered 2215 := addRow covered2214 count557 2113

theorem covered2216 : Covered 2216 := addRow covered2215 count23 2207

theorem covered2217 : Covered 2217 := addRow covered2216 count7 2213

theorem covered2218 : Covered 2218 := addRow covered2217 count389 2141

theorem covered2219 : Covered 2219 := addRow covered2218 count4079 1657

theorem covered2220 : Covered 2220 := addRow covered2219 count17 2213

theorem covered2221 : Covered 2221 := addRow covered2220 count61 2203

theorem covered2222 : Covered 2222 := addRow covered2221 count47 2207

theorem covered2223 : Covered 2223 := addRow covered2222 count53 2207

theorem covered2224 : Covered 2224 := addRow covered2223 count73 2203

theorem covered2225 : Covered 2225 := addRow covered2224 count1213 2027

theorem covered2226 : Covered 2226 := addRow covered2225 count41 2213

theorem covered2227 : Covered 2227 := addRow covered2226 count13 2221

theorem covered2228 : Covered 2228 := addRow covered2227 count47 2213

theorem covered2229 : Covered 2229 := addRow covered2228 count443 2143

theorem covered2230 : Covered 2230 := addRow covered2229 count83 2207

theorem covered2231 : Covered 2231 := addRow covered2230 count857 2083

theorem covered2232 : Covered 2232 := addRow covered2231 count1171 2039

theorem covered2233 : Covered 2233 := addRow covered2232 count113 2203

theorem covered2234 : Covered 2234 := addRow covered2233 count257 2179

theorem covered2235 : Covered 2235 := addRow covered2234 count43 2221

theorem covered2236 : Covered 2236 := addRow covered2235 count109 2207

theorem covered2237 : Covered 2237 := addRow covered2236 count113 2207

theorem covered2238 : Covered 2238 := addRow covered2237 count509 2141

theorem covered2239 : Covered 2239 := addRow covered2238 count1511 1999

theorem covered2240 : Covered 2240 := addRow covered2239 count103 2213

theorem covered2241 : Covered 2241 := addRow covered2240 count107 2213

theorem covered2242 : Covered 2242 := addRow covered2241 count307 2179

theorem covered2243 : Covered 2243 := addRow covered2242 count173 2203

theorem covered2244 : Covered 2244 := addRow covered2243 count17 2237

theorem covered2245 : Covered 2245 := addRow covered2244 count317 2179

theorem covered2246 : Covered 2246 := addRow covered2245 count23 2237

theorem covered2247 : Covered 2247 := addRow covered2246 count337 2179

theorem covered2248 : Covered 2248 := addRow covered2247 count11 2243

theorem covered2249 : Covered 2249 := addRow covered2248 count1459 2017

theorem covered2250 : Covered 2250 := addRow covered2249 count17 2243

theorem covered2251 : Covered 2251 := addRow covered2250 count37 2239

theorem covered2252 : Covered 2252 := addRow covered2251 count197 2207

theorem covered2253 : Covered 2253 := addRow covered2252 count3 2251

theorem covered2254 : Covered 2254 := addRow covered2253 count233 2203

theorem covered2255 : Covered 2255 := addRow covered2254 count1033 2081

theorem covered2256 : Covered 2256 := addRow covered2255 count191 2213

theorem covered2257 : Covered 2257 := addRow covered2256 count13 2251

theorem covered2258 : Covered 2258 := addRow covered2257 count47 2243

theorem covered2259 : Covered 2259 := addRow covered2258 count79 2237

theorem covered2260 : Covered 2260 := addRow covered2259 count83 2237

theorem covered2261 : Covered 2261 := addRow covered2260 count223 2213

theorem covered2262 : Covered 2262 := addRow covered2261 count653 2143

theorem covered2263 : Covered 2263 := addRow covered2262 count1223 2063

theorem covered2264 : Covered 2264 := addRow covered2263 count73 2243

theorem covered2265 : Covered 2265 := addRow covered2264 count293 2203

theorem covered2266 : Covered 2266 := addRow covered2265 count1051 2089

theorem covered2267 : Covered 2267 := addRow covered2266 count887 2113

theorem covered2268 : Covered 2268 := addRow covered2267 count313 2203

theorem covered2269 : Covered 2269 := addRow covered2268 count223 2221

theorem covered2270 : Covered 2270 := addRow covered2269 count643 2153

theorem covered2271 : Covered 2271 := addRow covered2270 count139 2237

theorem covered2272 : Covered 2272 := addRow covered2271 count137 2239

theorem covered2273 : Covered 2273 := addRow covered2272 count7 2269

theorem covered2274 : Covered 2274 := addRow covered2273 count283 2213

theorem covered2275 : Covered 2275 := addRow covered2274 count3 2273

theorem covered2276 : Covered 2276 := addRow covered2275 count23 2267

theorem covered2277 : Covered 2277 := addRow covered2276 count809 2137

theorem covered2278 : Covered 2278 := addRow covered2277 count1153 2087

theorem covered2279 : Covered 2279 := addRow covered2278 count317 2213

theorem covered2280 : Covered 2280 := addRow covered2279 count17 2273

theorem covered2281 : Covered 2281 := addRow covered2280 count1361 2063

theorem covered2282 : Covered 2282 := addRow covered2281 count379 2207

theorem covered2283 : Covered 2283 := addRow covered2282 count53 2267

theorem covered2284 : Covered 2284 := addRow covered2283 count47 2269

theorem covered2285 : Covered 2285 := addRow covered2284 count1033 2111

theorem covered2286 : Covered 2286 := addRow covered2285 count211 2239

theorem covered2287 : Covered 2287 := addRow covered2286 count43 2273

theorem covered2288 : Covered 2288 := addRow covered2287 count47 2273

theorem covered2289 : Covered 2289 := addRow covered2288 count3 2287

theorem covered2290 : Covered 2290 := addRow covered2289 count859 2141

theorem covered2291 : Covered 2291 := addRow covered2290 count787 2153

theorem covered2292 : Covered 2292 := addRow covered2291 count617 2179

theorem covered2293 : Covered 2293 := addRow covered2292 count443 2207

theorem covered2294 : Covered 2294 := addRow covered2293 count257 2239

theorem covered2295 : Covered 2295 := addRow covered2294 count193 2251

theorem covered2296 : Covered 2296 := addRow covered2295 count109 2267

theorem covered2297 : Covered 2297 := addRow covered2296 count29 2287

theorem covered2298 : Covered 2298 := addRow covered2297 count277 2239

theorem covered2299 : Covered 2299 := addRow covered2298 count281 2239

theorem covered2300 : Covered 2300 := addRow covered2299 count103 2273

theorem covered2301 : Covered 2301 := addRow covered2300 count457 2213

theorem covered2302 : Covered 2302 := addRow covered2301 count23 2293

theorem covered2303 : Covered 2303 := addRow covered2302 count541 2203

theorem covered2304 : Covered 2304 := addRow covered2303 count2027 1997

theorem covered2305 : Covered 2305 := addRow covered2304 count19 2297

theorem covered2306 : Covered 2306 := addRow covered2305 count23 2297

theorem covered2307 : Covered 2307 := addRow covered2306 count349 2237

theorem covered2308 : Covered 2308 := addRow covered2307 count167 2269

theorem covered2309 : Covered 2309 := addRow covered2308 count557 2207

theorem covered2310 : Covered 2310 := addRow covered2309 count1567 2063

theorem covered2311 : Covered 2311 := addRow covered2310 count89 2287

theorem covered2312 : Covered 2312 := addRow covered2311 count1637 2053

theorem covered2313 : Covered 2313 := addRow covered2312 count7 2309

theorem covered2314 : Covered 2314 := addRow covered2313 count5 2311

theorem covered2315 : Covered 2315 := addRow covered2314 count1667 2053

theorem covered2316 : Covered 2316 := addRow covered2315 count83 2293

theorem covered2317 : Covered 2317 := addRow covered2316 count229 2267

theorem covered2318 : Covered 2318 := addRow covered2317 count227 2269

theorem covered2319 : Covered 2319 := addRow covered2318 count79 2297

theorem covered2320 : Covered 2320 := addRow covered2319 count523 2221

theorem covered2321 : Covered 2321 := addRow covered2320 count223 2273

theorem covered2322 : Covered 2322 := addRow covered2321 count149 2287

theorem covered2323 : Covered 2323 := addRow covered2322 count251 2269

theorem covered2324 : Covered 2324 := addRow covered2323 count157 2287

theorem covered2325 : Covered 2325 := addRow covered2324 count107 2297

theorem covered2326 : Covered 2326 := addRow covered2325 count1621 2069

theorem covered2327 : Covered 2327 := addRow covered2326 count457 2239

theorem covered2328 : Covered 2328 := addRow covered2327 count67 2309

theorem covered2329 : Covered 2329 := addRow covered2328 count151 2293

theorem covered2330 : Covered 2330 := addRow covered2329 count157 2293

theorem covered2331 : Covered 2331 := addRow covered2330 count139 2297

theorem covered2332 : Covered 2332 := addRow covered2331 count419 2251

theorem covered2333 : Covered 2333 := addRow covered2332 count199 2287

theorem covered2334 : Covered 2334 := addRow covered2333 count1087 2153

theorem covered2335 : Covered 2335 := addRow covered2334 count317 2269

theorem covered2336 : Covered 2336 := addRow covered2335 count751 2203

theorem covered2337 : Covered 2337 := addRow covered2336 count193 2293

theorem covered2338 : Covered 2338 := addRow covered2337 count233 2287

theorem covered2339 : Covered 2339 := addRow covered2338 count359 2267

theorem covered2340 : Covered 2340 := addRow covered2339 count127 2309

theorem covered2341 : Covered 2341 := addRow covered2340 count223 2293

theorem covered2342 : Covered 2342 := addRow covered2341 count227 2293

theorem covered2343 : Covered 2343 := addRow covered2342 count199 2297

theorem covered2344 : Covered 2344 := addRow covered2343 count353 2273

theorem covered2345 : Covered 2345 := addRow covered2344 count139 2311

theorem covered2346 : Covered 2346 := addRow covered2345 count797 2207

theorem covered2347 : Covered 2347 := addRow covered2346 count43 2333

theorem covered2348 : Covered 2348 := addRow covered2347 count233 2297

theorem covered2349 : Covered 2349 := addRow covered2348 count719 2221

theorem covered2350 : Covered 2350 := addRow covered2349 count607 2239

theorem covered2351 : Covered 2351 := addRow covered2350 count37 2339

theorem covered2352 : Covered 2352 := addRow covered2351 count1031 2179

theorem covered2353 : Covered 2353 := addRow covered2352 count71 2333

theorem covered2354 : Covered 2354 := addRow covered2353 count877 2203

theorem covered2355 : Covered 2355 := addRow covered2354 count293 2293

theorem covered2356 : Covered 2356 := addRow covered2355 count211 2309

theorem covered2357 : Covered 2357 := addRow covered2356 count29 2347

theorem covered2358 : Covered 2358 := addRow covered2357 count389 2281

theorem covered2359 : Covered 2359 := addRow covered2358 count911 2203

theorem covered2360 : Covered 2360 := addRow covered2359 count103 2333

theorem covered2361 : Covered 2361 := addRow covered2360 count887 2207

theorem covered2362 : Covered 2362 := addRow covered2361 count907 2207

theorem covered2363 : Covered 2363 := addRow covered2362 count383 2287

theorem covered2364 : Covered 2364 := addRow covered2363 count97 2339

theorem covered2365 : Covered 2365 := addRow covered2364 count19 2357

theorem covered2366 : Covered 2366 := addRow covered2365 count937 2207

theorem covered2367 : Covered 2367 := addRow covered2366 count53 2351

theorem covered2368 : Covered 2368 := addRow covered2367 count103 2341

theorem covered2369 : Covered 2369 := addRow covered2368 count541 2269

theorem covered2370 : Covered 2370 := addRow covered2369 count109 2341

theorem covered2371 : Covered 2371 := addRow covered2370 count89 2347

theorem covered2372 : Covered 2372 := addRow covered2371 count47 2357

theorem covered2373 : Covered 2373 := addRow covered2372 count941 2213

theorem covered2374 : Covered 2374 := addRow covered2373 count5 2371

theorem covered2375 : Covered 2375 := addRow covered2374 count317 2309

theorem covered2376 : Covered 2376 := addRow covered2375 count157 2339

theorem covered2377 : Covered 2377 := addRow covered2376 count757 2243

theorem covered2378 : Covered 2378 := addRow covered2377 count197 2333

theorem covered2379 : Covered 2379 := addRow covered2378 count79 2357

theorem covered2380 : Covered 2380 := addRow covered2379 count607 2269

theorem covered2381 : Covered 2381 := addRow covered2380 count139 2347

theorem covered2382 : Covered 2382 := addRow covered2381 count149 2347

theorem covered2383 : Covered 2383 := addRow covered2382 count359 2311

theorem covered2384 : Covered 2384 := addRow covered2383 count509 2287

theorem covered2385 : Covered 2385 := addRow covered2384 count857 2237

theorem covered2386 : Covered 2386 := addRow covered2385 count523 2287

theorem covered2387 : Covered 2387 := addRow covered2386 count173 2347

theorem covered2388 : Covered 2388 := addRow covered2387 count467 2297

theorem covered2389 : Covered 2389 := addRow covered2388 count503 2293

theorem covered2390 : Covered 2390 := addRow covered2389 count23 2381

theorem covered2391 : Covered 2391 := addRow covered2390 count139 2357

theorem covered2392 : Covered 2392 := addRow covered2391 count73 2371

theorem covered2393 : Covered 2393 := addRow covered2392 count79 2371

theorem covered2394 : Covered 2394 := addRow covered2393 count59 2377

theorem covered2395 : Covered 2395 := addRow covered2394 count163 2357

theorem covered2396 : Covered 2396 := addRow covered2395 count67 2377

theorem covered2397 : Covered 2397 := addRow covered2396 count173 2357

theorem covered2398 : Covered 2398 := addRow covered2397 count11 2393

theorem covered2399 : Covered 2399 := addRow covered2398 count53 2383

theorem covered2400 : Covered 2400 := addRow covered2399 count1567 2153

theorem covered2401 : Covered 2401 := addRow covered2400 count61 2383

theorem covered2402 : Covered 2402 := addRow covered2401 count5 2399

theorem covered2403 : Covered 2403 := addRow covered2402 count311 2339

theorem covered2404 : Covered 2404 := addRow covered2403 count47 2389

theorem covered2405 : Covered 2405 := addRow covered2404 count1231 2203

theorem covered2406 : Covered 2406 := addRow covered2405 count109 2377

theorem covered2407 : Covered 2407 := addRow covered2406 count43 2393

theorem covered2408 : Covered 2408 := addRow covered2407 count709 2281

theorem covered2409 : Covered 2409 := addRow covered2408 count719 2281

theorem covered2410 : Covered 2410 := addRow covered2409 count103 2383

theorem covered2411 : Covered 2411 := addRow covered2410 count37 2399

theorem covered2412 : Covered 2412 := addRow covered2411 count653 2293

theorem covered2413 : Covered 2413 := addRow covered2412 count113 2383

theorem covered2414 : Covered 2414 := addRow covered2413 count97 2389

theorem covered2415 : Covered 2415 := addRow covered2414 count139 2381

theorem covered2416 : Covered 2416 := addRow covered2415 count137 2383

theorem covered2417 : Covered 2417 := addRow covered2416 count107 2389

theorem covered2418 : Covered 2418 := addRow covered2417 count401 2339

theorem covered2419 : Covered 2419 := addRow covered2418 count293 2357

theorem covered2420 : Covered 2420 := addRow covered2419 count103 2393

theorem covered2421 : Covered 2421 := addRow covered2420 count131 2389

theorem covered2422 : Covered 2422 := addRow covered2421 count313 2357

theorem covered2423 : Covered 2423 := addRow covered2422 count463 2333

theorem covered2424 : Covered 2424 := addRow covered2423 count97 2399

theorem covered2425 : Covered 2425 := addRow covered2424 count19 2417

theorem covered2426 : Covered 2426 := addRow covered2425 count137 2393

theorem covered2427 : Covered 2427 := addRow covered2426 count457 2339

theorem covered2428 : Covered 2428 := addRow covered2427 count389 2351

theorem covered2429 : Covered 2429 := addRow covered2428 count13 2423

theorem covered2430 : Covered 2430 := addRow covered2429 count859 2281

theorem covered2431 : Covered 2431 := addRow covered2430 count131 2399

theorem covered2432 : Covered 2432 := addRow covered2431 count937 2273

theorem covered2433 : Covered 2433 := addRow covered2432 count383 2357

theorem covered2434 : Covered 2434 := addRow covered2433 count197 2389

theorem covered2435 : Covered 2435 := addRow covered2434 count821 2293

theorem covered2436 : Covered 2436 := addRow covered2435 count797 2297

theorem covered2437 : Covered 2437 := addRow covered2436 count193 2393

theorem covered2438 : Covered 2438 := addRow covered2437 count269 2381

theorem covered2439 : Covered 2439 := addRow covered2438 count79 2417

theorem covered2440 : Covered 2440 := addRow covered2439 count109 2411

theorem covered2441 : Covered 2441 := addRow covered2440 count7 2437

theorem covered2442 : Covered 2442 := addRow covered2441 count439 2357

theorem covered2443 : Covered 2443 := addRow covered2442 count3 2441

theorem covered2444 : Covered 2444 := addRow covered2443 count73 2423

theorem covered2445 : Covered 2445 := addRow covered2444 count373 2371

theorem covered2446 : Covered 2446 := addRow covered2445 count1499 2207

theorem covered2447 : Covered 2447 := addRow covered2446 count113 2417

theorem covered2448 : Covered 2448 := addRow covered2447 count97 2423

theorem covered2449 : Covered 2449 := addRow covered2448 count3 2447

theorem covered2450 : Covered 2450 := addRow covered2449 count367 2377

theorem covered2451 : Covered 2451 := addRow covered2450 count107 2423

theorem covered2452 : Covered 2452 := addRow covered2451 count277 2393

theorem covered2453 : Covered 2453 := addRow covered2452 count251 2399

theorem covered2454 : Covered 2454 := addRow covered2453 count59 2437

theorem covered2455 : Covered 2455 := addRow covered2454 count593 2347

theorem covered2456 : Covered 2456 := addRow covered2455 count439 2371

theorem covered2457 : Covered 2457 := addRow covered2456 count271 2399

theorem covered2458 : Covered 2458 := addRow covered2457 count419 2377

theorem covered2459 : Covered 2459 := addRow covered2458 count79 2437

theorem covered2460 : Covered 2460 := addRow covered2459 count83 2437

theorem covered2461 : Covered 2461 := addRow covered2460 count163 2423

theorem covered2462 : Covered 2462 := addRow covered2461 count347 2393

theorem covered2463 : Covered 2463 := addRow covered2462 count79 2441

theorem covered2464 : Covered 2464 := addRow covered2463 count643 2347

theorem covered2465 : Covered 2465 := addRow covered2464 count89 2441

theorem covered2466 : Covered 2466 := addRow covered2465 count653 2347

theorem covered2467 : Covered 2467 := addRow covered2466 count1013 2297

theorem covered2468 : Covered 2468 := addRow covered2467 count73 2447

theorem covered2469 : Covered 2469 := addRow covered2468 count929 2311

theorem covered2470 : Covered 2470 := addRow covered2469 count83 2447

theorem covered2471 : Covered 2471 := addRow covered2470 count37 2459

theorem covered2472 : Covered 2472 := addRow covered2471 count149 2437

theorem covered2473 : Covered 2473 := addRow covered2472 count463 2383

theorem covered2474 : Covered 2474 := addRow covered2473 count643 2357

theorem covered2475 : Covered 2475 := addRow covered2474 count19 2467

theorem covered2476 : Covered 2476 := addRow covered2475 count1237 2273

theorem covered2477 : Covered 2477 := addRow covered2476 count29 2467

theorem covered2478 : Covered 2478 := addRow covered2477 count773 2341

theorem covered2479 : Covered 2479 := addRow covered2478 count13 2473

theorem covered2480 : Covered 2480 := addRow covered2479 count563 2377

theorem covered2481 : Covered 2481 := addRow covered2480 count139 2447

theorem covered2482 : Covered 2482 := addRow covered2481 count23 2473

theorem covered2483 : Covered 2483 := addRow covered2482 count53 2467

theorem covered2484 : Covered 2484 := addRow covered2483 count877 2333

theorem covered2485 : Covered 2485 := addRow covered2484 count19 2477

theorem covered2486 : Covered 2486 := addRow covered2485 count347 2417

theorem covered2487 : Covered 2487 := addRow covered2486 count43 2473

theorem covered2488 : Covered 2488 := addRow covered2487 count47 2473

theorem covered2489 : Covered 2489 := addRow covered2488 count317 2423

theorem covered2490 : Covered 2490 := addRow covered2489 count127 2459

theorem covered2491 : Covered 2491 := addRow covered2490 count43 2477

theorem covered2492 : Covered 2492 := addRow covered2491 count379 2417

theorem covered2493 : Covered 2493 := addRow covered2492 count53 2477

theorem covered2494 : Covered 2494 := addRow covered2493 count547 2393

theorem covered2495 : Covered 2495 := addRow covered2494 count223 2447

theorem covered2496 : Covered 2496 := addRow covered2495 count617 2383

theorem covered2497 : Covered 2497 := addRow covered2496 count373 2423

theorem covered2498 : Covered 2498 := addRow covered2497 count167 2459

theorem covered2499 : Covered 2499 := addRow covered2498 count541 2399

theorem covered2500 : Covered 2500 := addRow covered2499 count307 2437

theorem covered2501 : Covered 2501 := addRow covered2500 count1667 2239

theorem covered2502 : Covered 2502 := addRow covered2501 count191 2459

theorem covered2503 : Covered 2503 := addRow covered2502 count113 2473

theorem covered2504 : Covered 2504 := addRow covered2503 count449 2417

theorem covered2505 : Covered 2505 := addRow covered2504 count1973 2207

theorem covered2506 : Covered 2506 := addRow covered2505 count109 2477

theorem covered2507 : Covered 2507 := addRow covered2506 count769 2371

theorem covered2508 : Covered 2508 := addRow covered2507 count773 2371

theorem covered2509 : Covered 2509 := addRow covered2508 count13 2503

theorem covered2510 : Covered 2510 := addRow covered2509 count17 2503

theorem covered2511 : Covered 2511 := addRow covered2510 count373 2437

theorem covered2512 : Covered 2512 := addRow covered2511 count149 2477

theorem covered2513 : Covered 2513 := addRow covered2512 count317 2447

theorem covered2514 : Covered 2514 := addRow covered2513 count691 2389

theorem covered2515 : Covered 2515 := addRow covered2514 count929 2357

theorem covered2516 : Covered 2516 := addRow covered2515 count523 2417

theorem covered2517 : Covered 2517 := addRow covered2516 count173 2477

theorem covered2518 : Covered 2518 := addRow covered2517 count197 2473

theorem covered2519 : Covered 2519 := addRow covered2518 count281 2459

theorem covered2520 : Covered 2520 := addRow covered2519 count1409 2297

theorem covered2521 : Covered 2521 := addRow covered2520 count193 2477

theorem covered2522 : Covered 2522 := addRow covered2521 count439 2437

theorem covered2523 : Covered 2523 := addRow covered2522 count757 2389

theorem covered2524 : Covered 2524 := addRow covered2523 count587 2417

theorem covered2525 : Covered 2525 := addRow covered2524 count1321 2309

theorem covered2526 : Covered 2526 := addRow covered2525 count83 2503

theorem covered2527 : Covered 2527 := addRow covered2526 count337 2459

theorem covered2528 : Covered 2528 := addRow covered2527 count419 2447

theorem covered2529 : Covered 2529 := addRow covered2528 count577 2423

theorem covered2530 : Covered 2530 := addRow covered2529 count859 2381

theorem covered2531 : Covered 2531 := addRow covered2530 count271 2473

theorem covered2532 : Covered 2532 := addRow covered2531 count1171 2339

theorem covered2533 : Covered 2533 := addRow covered2532 count263 2477

theorem covered2534 : Covered 2534 := addRow covered2533 count509 2437

theorem covered2535 : Covered 2535 := addRow covered2534 count683 2411

theorem covered2536 : Covered 2536 := addRow covered2535 count499 2441

theorem covered2537 : Covered 2537 := addRow covered2536 count1619 2281

theorem covered2538 : Covered 2538 := addRow covered2537 count1087 2357

theorem covered2539 : Covered 2539 := addRow covered2538 count929 2381

theorem covered2540 : Covered 2540 := addRow covered2539 count563 2437

theorem covered2541 : Covered 2541 := addRow covered2540 count337 2473

theorem covered2542 : Covered 2542 := addRow covered2541 count167 2503

theorem covered2543 : Covered 2543 := addRow covered2542 count577 2437

theorem covered2544 : Covered 2544 := addRow covered2543 count563 2441

theorem covered2545 : Covered 2545 := addRow covered2544 count953 2383

theorem covered2546 : Covered 2546 := addRow covered2545 count727 2417

theorem covered2547 : Covered 2547 := addRow covered2546 count193 2503

theorem covered2548 : Covered 2548 := addRow covered2547 count691 2423

theorem covered2549 : Covered 2549 := addRow covered2548 count557 2447

theorem covered2550 : Covered 2550 := addRow covered2549 count947 2389

theorem covered2551 : Covered 2551 := addRow covered2550 count997 2383

theorem covered2552 : Covered 2552 := addRow covered2551 count487 2459

theorem covered2553 : Covered 2553 := addRow covered2552 count887 2399

theorem covered2554 : Covered 2554 := addRow covered2553 count47 2539

theorem covered2555 : Covered 2555 := addRow covered2554 count911 2399

theorem covered2556 : Covered 2556 := addRow covered2555 count149 2521

theorem covered2557 : Covered 2557 := addRow covered2556 count43 2543

theorem covered2558 : Covered 2558 := addRow covered2557 count937 2399

theorem covered2559 : Covered 2559 := addRow covered2558 count479 2467

theorem covered2560 : Covered 2560 := addRow covered2559 count487 2467

theorem covered2561 : Covered 2561 := addRow covered2560 count37 2549

theorem covered2562 : Covered 2562 := addRow covered2561 count2351 2213

theorem covered2563 : Covered 2563 := addRow covered2562 count673 2441

theorem covered2564 : Covered 2564 := addRow covered2563 count467 2473

theorem covered2565 : Covered 2565 := addRow covered2564 count139 2531

theorem covered2566 : Covered 2566 := addRow covered2565 count83 2543

theorem covered2567 : Covered 2567 := addRow covered2566 count29 2557

theorem covered2568 : Covered 2568 := addRow covered2567 count547 2467

theorem covered2569 : Covered 2569 := addRow covered2568 count223 2521

theorem covered2570 : Covered 2570 := addRow covered2569 count1051 2393

theorem covered2571 : Covered 2571 := addRow covered2570 count107 2543

theorem covered2572 : Covered 2572 := addRow covered2571 count3083 2131

theorem covered2573 : Covered 2573 := addRow covered2572 count541 2473

theorem covered2574 : Covered 2574 := addRow covered2573 count127 2543

theorem covered2575 : Covered 2575 := addRow covered2574 count101 2549

theorem covered2576 : Covered 2576 := addRow covered2575 count157 2539

theorem covered2577 : Covered 2577 := addRow covered2576 count373 2503

theorem covered2578 : Covered 2578 := addRow covered2577 count947 2417

theorem covered2579 : Covered 2579 := addRow covered2578 count613 2467

theorem covered2580 : Covered 2580 := addRow covered2579 count1087 2399

theorem covered2581 : Covered 2581 := addRow covered2580 count1013 2411

theorem covered2582 : Covered 2582 := addRow covered2581 count233 2531

theorem covered2583 : Covered 2583 := addRow covered2582 count7 2579

theorem covered2584 : Covered 2584 := addRow covered2583 count607 2473

theorem covered2585 : Covered 2585 := addRow covered2584 count647 2467

theorem covered2586 : Covered 2586 := addRow covered2585 count1237 2383

theorem covered2587 : Covered 2587 := addRow covered2586 count113 2557

theorem covered2588 : Covered 2588 := addRow covered2587 count197 2543

theorem covered2589 : Covered 2589 := addRow covered2588 count443 2503

theorem covered2590 : Covered 2590 := addRow covered2589 count617 2477

theorem covered2591 : Covered 2591 := addRow covered2590 count139 2557

theorem covered2592 : Covered 2592 := addRow covered2591 count191 2549

theorem covered2593 : Covered 2593 := addRow covered2592 count839 2447

theorem covered2594 : Covered 2594 := addRow covered2593 count47 2579

theorem covered2595 : Covered 2595 := addRow covered2594 count193 2551

theorem covered2596 : Covered 2596 := addRow covered2595 count487 2503

theorem covered2597 : Covered 2597 := addRow covered2596 count271 2539

theorem covered2598 : Covered 2598 := addRow covered2597 count797 2459

theorem covered2599 : Covered 2599 := addRow covered2598 count71 2579

theorem covered2600 : Covered 2600 := addRow covered2599 count677 2477

theorem covered2601 : Covered 2601 := addRow covered2600 count1231 2399

theorem covered2602 : Covered 2602 := addRow covered2601 count307 2539

theorem covered2603 : Covered 2603 := addRow covered2602 count827 2459

theorem covered2604 : Covered 2604 := addRow covered2603 count773 2467

theorem covered2605 : Covered 2605 := addRow covered2604 count433 2521

theorem covered2606 : Covered 2606 := addRow covered2605 count2039 2297

theorem covered2607 : Covered 2607 := addRow covered2606 count337 2539

theorem covered2608 : Covered 2608 := addRow covered2607 count59 2591

theorem covered2609 : Covered 2609 := addRow covered2608 count239 2557

theorem covered2610 : Covered 2610 := addRow covered2609 count877 2459

theorem covered2611 : Covered 2611 := addRow covered2610 count409 2531

theorem covered2612 : Covered 2612 := addRow covered2611 count977 2447

theorem covered2613 : Covered 2613 := addRow covered2612 count79 2591

theorem covered2614 : Covered 2614 := addRow covered2613 count2179 2287

theorem covered2615 : Covered 2615 := addRow covered2614 count317 2549

theorem covered2616 : Covered 2616 := addRow covered2615 count17 2609

theorem covered2617 : Covered 2617 := addRow covered2616 count809 2477

theorem covered2618 : Covered 2618 := addRow covered2617 count401 2539

theorem covered2619 : Covered 2619 := addRow covered2618 count641 2503

theorem covered2620 : Covered 2620 := addRow covered2619 count103 2593

theorem covered2621 : Covered 2621 := addRow covered2620 count397 2543

theorem covered2622 : Covered 2622 := addRow covered2621 count41 2609

theorem covered2623 : Covered 2623 := addRow covered2622 count863 2473

theorem covered2624 : Covered 2624 := addRow covered2623 count5 2621

theorem covered2625 : Covered 2625 := addRow covered2624 count1609 2371

theorem covered2626 : Covered 2626 := addRow covered2625 count149 2591

theorem covered2627 : Covered 2627 := addRow covered2626 count61 2609

theorem covered2628 : Covered 2628 := addRow covered2627 count389 2551

theorem covered2629 : Covered 2629 := addRow covered2628 count151 2593

theorem covered2630 : Covered 2630 := addRow covered2629 count967 2467

theorem covered2631 : Covered 2631 := addRow covered2630 count29 2621

theorem covered2632 : Covered 2632 := addRow covered2631 count461 2543

theorem covered2633 : Covered 2633 := addRow covered2632 count53 2617

theorem covered2634 : Covered 2634 := addRow covered2633 count389 2557

theorem covered2635 : Covered 2635 := addRow covered2634 count397 2557

theorem covered2636 : Covered 2636 := addRow covered2635 count439 2551

theorem covered2637 : Covered 2637 := addRow covered2636 count971 2473

theorem covered2638 : Covered 2638 := addRow covered2637 count449 2551

theorem covered2639 : Covered 2639 := addRow covered2638 count79 2617

theorem covered2640 : Covered 2640 := addRow covered2639 count17 2633

theorem covered2641 : Covered 2641 := addRow covered2640 count131 2609

theorem covered2642 : Covered 2642 := addRow covered2641 count1993 2341

theorem covered2643 : Covered 2643 := addRow covered2642 count443 2557

theorem covered2644 : Covered 2644 := addRow covered2643 count1433 2417

theorem covered2645 : Covered 2645 := addRow covered2644 count37 2633

theorem covered2646 : Covered 2646 := addRow covered2645 count1009 2477

theorem covered2647 : Covered 2647 := addRow covered2646 count1699 2381

theorem covered2648 : Covered 2648 := addRow covered2647 count127 2617

theorem covered2649 : Covered 2649 := addRow covered2648 count3 2647

theorem covered2650 : Covered 2650 := addRow covered2649 count607 2539

theorem covered2651 : Covered 2651 := addRow covered2650 count1033 2477

theorem covered2652 : Covered 2652 := addRow covered2651 count367 2579

theorem covered2653 : Covered 2653 := addRow covered2652 count601 2543

theorem covered2654 : Covered 2654 := addRow covered2653 count283 2593

theorem covered2655 : Covered 2655 := addRow covered2654 count3023 2221

theorem covered2656 : Covered 2656 := addRow covered2655 count23 2647

theorem covered2657 : Covered 2657 := addRow covered2656 count1097 2473

theorem covered2658 : Covered 2658 := addRow covered2657 count179 2617

theorem covered2659 : Covered 2659 := addRow covered2658 count557 2557

theorem covered2660 : Covered 2660 := addRow covered2659 count1093 2477

theorem covered2661 : Covered 2661 := addRow covered2660 count107 2633

theorem covered2662 : Covered 2662 := addRow covered2661 count347 2593

theorem covered2663 : Covered 2663 := addRow covered2662 count13 2657

theorem covered2664 : Covered 2664 := addRow covered2663 count11 2659

theorem covered2665 : Covered 2665 := addRow covered2664 count131 2633

theorem covered2666 : Covered 2666 := addRow covered2665 count1613 2411

theorem covered2667 : Covered 2667 := addRow covered2666 count7 2663

theorem covered2668 : Covered 2668 := addRow covered2667 count1153 2477

theorem covered2669 : Covered 2669 := addRow covered2668 count983 2503

theorem covered2670 : Covered 2670 := addRow covered2669 count661 2549

theorem covered2671 : Covered 2671 := addRow covered2670 count37 2659

theorem covered2672 : Covered 2672 := addRow covered2671 count97 2647

theorem covered2673 : Covered 2673 := addRow covered2672 count1459 2441

theorem covered2674 : Covered 2674 := addRow covered2673 count691 2549

theorem covered2675 : Covered 2675 := addRow covered2674 count421 2593

theorem covered2676 : Covered 2676 := addRow covered2675 count331 2609

theorem covered2677 : Covered 2677 := addRow covered2676 count337 2609

theorem covered2678 : Covered 2678 := addRow covered2677 count797 2539

theorem covered2679 : Covered 2679 := addRow covered2678 count1459 2447

theorem covered2680 : Covered 2680 := addRow covered2679 count83 2657

theorem covered2681 : Covered 2681 := addRow covered2680 count683 2557

theorem covered2682 : Covered 2682 := addRow covered2681 count149 2647

theorem covered2683 : Covered 2683 := addRow covered2682 count1657 2423

theorem covered2684 : Covered 2684 := addRow covered2683 count233 2633

theorem covered2685 : Covered 2685 := addRow covered2684 count19 2677

theorem covered2686 : Covered 2686 := addRow covered2685 count487 2593

theorem covered2687 : Covered 2687 := addRow covered2686 count503 2591

theorem covered2688 : Covered 2688 := addRow covered2687 count797 2549

theorem covered2689 : Covered 2689 := addRow covered2688 count13 2683

theorem covered2690 : Covered 2690 := addRow covered2689 count523 2591

theorem covered2691 : Covered 2691 := addRow covered2690 count139 2657

theorem covered2692 : Covered 2692 := addRow covered2691 count73 2671

theorem covered2693 : Covered 2693 := addRow covered2692 count7 2689

theorem covered2694 : Covered 2694 := addRow covered2693 count547 2593

theorem covered2695 : Covered 2695 := addRow covered2694 count3 2693

theorem covered2696 : Covered 2696 := addRow covered2695 count67 2677

theorem covered2697 : Covered 2697 := addRow covered2696 count229 2647

theorem covered2698 : Covered 2698 := addRow covered2697 count313 2633

theorem covered2699 : Covered 2699 := addRow covered2698 count1459 2467

theorem covered2700 : Covered 2700 := addRow covered2699 count661 2579

theorem covered2701 : Covered 2701 := addRow covered2700 count61 2683

theorem covered2702 : Covered 2702 := addRow covered2701 count677 2579

theorem covered2703 : Covered 2703 := addRow covered2702 count53 2687

theorem covered2704 : Covered 2704 := addRow covered2703 count883 2551

theorem covered2705 : Covered 2705 := addRow covered2704 count139 2671

theorem covered2706 : Covered 2706 := addRow covered2705 count367 2633

theorem covered2707 : Covered 2707 := addRow covered2706 count463 2617

theorem covered2708 : Covered 2708 := addRow covered2707 count47 2693

theorem covered2709 : Covered 2709 := addRow covered2708 count293 2647

theorem covered2710 : Covered 2710 := addRow covered2709 count307 2647

theorem covered2711 : Covered 2711 := addRow covered2710 count647 2593

theorem covered2712 : Covered 2712 := addRow covered2711 count41 2699

theorem covered2713 : Covered 2713 := addRow covered2712 count71 2693

theorem covered2714 : Covered 2714 := addRow covered2713 count127 2683

theorem covered2715 : Covered 2715 := addRow covered2714 count929 2557

theorem covered2716 : Covered 2716 := addRow covered2715 count109 2687

theorem covered2717 : Covered 2717 := addRow covered2716 count107 2689

theorem covered2718 : Covered 2718 := addRow covered2717 count283 2657

theorem covered2719 : Covered 2719 := addRow covered2718 count37 2707

theorem covered2720 : Covered 2720 := addRow covered2719 count103 2693

theorem covered2721 : Covered 2721 := addRow covered2720 count29 2711

theorem covered2722 : Covered 2722 := addRow covered2721 count277 2663

theorem covered2723 : Covered 2723 := addRow covered2722 count199 2677

theorem covered2724 : Covered 2724 := addRow covered2723 count31 2713

theorem covered2725 : Covered 2725 := addRow covered2724 count593 2617

theorem covered2726 : Covered 2726 := addRow covered2725 count157 2689

theorem covered2727 : Covered 2727 := addRow covered2726 count53 2711

theorem covered2728 : Covered 2728 := addRow covered2727 count179 2687

theorem covered2729 : Covered 2729 := addRow covered2728 count1151 2539

theorem covered2730 : Covered 2730 := addRow covered2729 count1607 2477

theorem covered2731 : Covered 2731 := addRow covered2730 count89 2707

theorem covered2732 : Covered 2732 := addRow covered2731 count283 2671

theorem covered2733 : Covered 2733 := addRow covered2732 count173 2693

theorem covered2734 : Covered 2734 := addRow covered2733 count11 2729

theorem covered2735 : Covered 2735 := addRow covered2734 count619 2621

theorem covered2736 : Covered 2736 := addRow covered2735 count83 2713

theorem covered2737 : Covered 2737 := addRow covered2736 count13 2731

theorem covered2738 : Covered 2738 := addRow covered2737 count97 2713

theorem covered2739 : Covered 2739 := addRow covered2738 count263 2683

theorem covered2740 : Covered 2740 := addRow covered2739 count2699 2347

theorem covered2741 : Covered 2741 := addRow covered2740 count139 2707

theorem covered2742 : Covered 2742 := addRow covered2741 count313 2677

theorem covered2743 : Covered 2743 := addRow covered2742 count3 2741

theorem covered2744 : Covered 2744 := addRow covered2743 count257 2689

theorem covered2745 : Covered 2745 := addRow covered2744 count337 2677

theorem covered2746 : Covered 2746 := addRow covered2745 count307 2683

theorem covered2747 : Covered 2747 := addRow covered2746 count1877 2459

theorem covered2748 : Covered 2748 := addRow covered2747 count67 2729

theorem covered2749 : Covered 2749 := addRow covered2748 count317 2683

theorem covered2750 : Covered 2750 := addRow covered2749 count23 2741

theorem covered2751 : Covered 2751 := addRow covered2750 count163 2713

theorem covered2752 : Covered 2752 := addRow covered2751 count241 2699

theorem covered2753 : Covered 2753 := addRow covered2752 count79 2731

theorem covered2754 : Covered 2754 := addRow covered2753 count2221 2423

theorem covered2755 : Covered 2755 := addRow covered2754 count593 2647

theorem covered2756 : Covered 2756 := addRow covered2755 count157 2719

theorem covered2757 : Covered 2757 := addRow covered2756 count311 2693

theorem covered2758 : Covered 2758 := addRow covered2757 count11 2753

theorem covered2759 : Covered 2759 := addRow covered2758 count239 2707

theorem covered2760 : Covered 2760 := addRow covered2759 count877 2609

theorem covered2761 : Covered 2761 := addRow covered2760 count229 2711

theorem covered2762 : Covered 2762 := addRow covered2761 count137 2729

theorem covered2763 : Covered 2763 := addRow covered2762 count1459 2531

theorem covered2764 : Covered 2764 := addRow covered2763 count47 2749

theorem covered2765 : Covered 2765 := addRow covered2764 count2957 2339

theorem covered2766 : Covered 2766 := addRow covered2765 count241 2713

theorem covered2767 : Covered 2767 := addRow covered2766 count43 2753

theorem covered2768 : Covered 2768 := addRow covered2767 count227 2719

theorem covered2769 : Covered 2769 := addRow covered2768 count293 2707

theorem covered2770 : Covered 2770 := addRow covered2769 count307 2707

theorem covered2771 : Covered 2771 := addRow covered2770 count457 2683

theorem covered2772 : Covered 2772 := addRow covered2771 count277 2713

theorem covered2773 : Covered 2773 := addRow covered2772 count293 2711

theorem covered2774 : Covered 2774 := addRow covered2773 count97 2749

theorem covered2775 : Covered 2775 := addRow covered2774 count421 2693

theorem covered2776 : Covered 2776 := addRow covered2775 count211 2729

theorem covered2777 : Covered 2777 := addRow covered2776 count29 2767

theorem covered2778 : Covered 2778 := addRow covered2777 count467 2687

theorem covered2779 : Covered 2779 := addRow covered2778 count223 2731

theorem covered2780 : Covered 2780 := addRow covered2779 count127 2749

theorem covered2781 : Covered 2781 := addRow covered2780 count43 2767

theorem covered2782 : Covered 2782 := addRow covered2781 count461 2693

theorem covered2783 : Covered 2783 := addRow covered2782 count113 2753

theorem covered2784 : Covered 2784 := addRow covered2783 count877 2633

theorem covered2785 : Covered 2785 := addRow covered2784 count19 2777

theorem covered2786 : Covered 2786 := addRow covered2785 count367 2713

theorem covered2787 : Covered 2787 := addRow covered2786 count199 2741

theorem covered2788 : Covered 2788 := addRow covered2787 count269 2731

theorem covered2789 : Covered 2789 := addRow covered2788 count79 2767

theorem covered2790 : Covered 2790 := addRow covered2789 count1009 2621

theorem covered2791 : Covered 2791 := addRow covered2790 count433 2707

theorem covered2792 : Covered 2792 := addRow covered2791 count191 2749

theorem covered2793 : Covered 2793 := addRow covered2792 count7 2789

theorem covered2794 : Covered 2794 := addRow covered2793 count5 2791

theorem covered2795 : Covered 2795 := addRow covered2794 count433 2711

theorem covered2796 : Covered 2796 := addRow covered2795 count109 2767

theorem covered2797 : Covered 2797 := addRow covered2796 count193 2753

theorem covered2798 : Covered 2798 := addRow covered2797 count709 2671

theorem covered2799 : Covered 2799 := addRow covered2798 count19 2791

theorem covered2800 : Covered 2800 := addRow covered2799 count3203 2347

theorem covered2801 : Covered 2801 := addRow covered2800 count89 2777

theorem covered2802 : Covered 2802 := addRow covered2801 count241 2749

theorem covered2803 : Covered 2803 := addRow covered2802 count13 2797

theorem covered2804 : Covered 2804 := addRow covered2803 count853 2657

theorem covered2805 : Covered 2805 := addRow covered2804 count673 2683

theorem covered2806 : Covered 2806 := addRow covered2805 count499 2711

theorem covered2807 : Covered 2807 := addRow covered2806 count7 2803

theorem covered2808 : Covered 2808 := addRow covered2807 count179 2767

theorem covered2809 : Covered 2809 := addRow covered2808 count2357 2459

theorem covered2810 : Covered 2810 := addRow covered2809 count643 2693

theorem covered2811 : Covered 2811 := addRow covered2810 count409 2731

theorem covered2812 : Covered 2812 := addRow covered2811 count353 2741

theorem covered2813 : Covered 2813 := addRow covered2812 count491 2719

theorem covered2814 : Covered 2814 := addRow covered2813 count691 2689

theorem covered2815 : Covered 2815 := addRow covered2814 count163 2777

theorem covered2816 : Covered 2816 := addRow covered2815 count331 2749

theorem covered2817 : Covered 2817 := addRow covered2816 count43 2803

theorem covered2818 : Covered 2818 := addRow covered2817 count233 2767

theorem covered2819 : Covered 2819 := addRow covered2818 count79 2797

theorem covered2820 : Covered 2820 := addRow covered2819 count599 2711

theorem covered2821 : Covered 2821 := addRow covered2820 count757 2687

theorem covered2822 : Covered 2822 := addRow covered2821 count1039 2647

theorem covered2823 : Covered 2823 := addRow covered2822 count479 2731

theorem covered2824 : Covered 2824 := addRow covered2823 count73 2803

theorem covered2825 : Covered 2825 := addRow covered2824 count151 2789

theorem covered2826 : Covered 2826 := addRow covered2825 count149 2791

theorem covered2827 : Covered 2827 := addRow covered2826 count397 2749

theorem covered2828 : Covered 2828 := addRow covered2827 count509 2731

theorem covered2829 : Covered 2829 := addRow covered2828 count163 2791

theorem covered2830 : Covered 2830 := addRow covered2829 count643 2713

theorem covered2831 : Covered 2831 := addRow covered2830 count557 2729

theorem covered2832 : Covered 2832 := addRow covered2831 count149 2797

theorem covered2833 : Covered 2833 := addRow covered2832 count1049 2657

theorem covered2834 : Covered 2834 := addRow covered2833 count47 2819

theorem covered2835 : Covered 2835 := addRow covered2834 count139 2801

theorem covered2836 : Covered 2836 := addRow covered2835 count137 2803

theorem covered2837 : Covered 2837 := addRow covered2836 count199 2791

theorem covered2838 : Covered 2838 := addRow covered2837 count461 2749

theorem covered2839 : Covered 2839 := addRow covered2838 count13 2833

theorem covered2840 : Covered 2840 := addRow covered2839 count607 2729

theorem covered2841 : Covered 2841 := addRow covered2840 count193 2797

theorem covered2842 : Covered 2842 := addRow covered2841 count379 2767

theorem covered2843 : Covered 2843 := addRow covered2842 count317 2777

theorem covered2844 : Covered 2844 := addRow covered2843 count877 2693

theorem covered2845 : Covered 2845 := addRow covered2844 count3 2843

theorem covered2846 : Covered 2846 := addRow covered2845 count487 2753

theorem covered2847 : Covered 2847 := addRow covered2846 count29 2837

theorem covered2848 : Covered 2848 := addRow covered2847 count197 2803

theorem covered2849 : Covered 2849 := addRow covered2848 count503 2753

theorem covered2850 : Covered 2850 := addRow covered2849 count127 2819

theorem covered2851 : Covered 2851 := addRow covered2850 count787 2713

theorem covered2852 : Covered 2852 := addRow covered2851 count23 2843

theorem covered2853 : Covered 2853 := addRow covered2852 count443 2767

theorem covered2854 : Covered 2854 := addRow covered2853 count1279 2647

theorem covered2855 : Covered 2855 := addRow covered2854 count557 2753

theorem covered2856 : Covered 2856 := addRow covered2855 count587 2749

theorem covered2857 : Covered 2857 := addRow covered2856 count863 2707

theorem covered2858 : Covered 2858 := addRow covered2857 count283 2797

theorem covered2859 : Covered 2859 := addRow covered2858 count2633 2477

theorem covered2860 : Covered 2860 := addRow covered2859 count607 2749

theorem covered2861 : Covered 2861 := addRow covered2860 count107 2833

theorem covered2862 : Covered 2862 := addRow covered2861 count277 2803

theorem covered2863 : Covered 2863 := addRow covered2862 count113 2833

theorem covered2864 : Covered 2864 := addRow covered2863 count5 2861

theorem covered2865 : Covered 2865 := addRow covered2864 count19 2857

theorem covered2866 : Covered 2866 := addRow covered2865 count109 2837

theorem covered2867 : Covered 2867 := addRow covered2866 count311 2803

theorem covered2868 : Covered 2868 := addRow covered2867 count97 2843

theorem covered2869 : Covered 2869 := addRow covered2868 count479 2777

theorem covered2870 : Covered 2870 := addRow covered2869 count103 2843

theorem covered2871 : Covered 2871 := addRow covered2870 count337 2803

theorem covered2872 : Covered 2872 := addRow covered2871 count167 2833

theorem covered2873 : Covered 2873 := addRow covered2872 count983 2707

theorem covered2874 : Covered 2874 := addRow covered2873 count509 2777

theorem covered2875 : Covered 2875 := addRow covered2874 count89 2851

theorem covered2876 : Covered 2876 := addRow covered2875 count167 2837

theorem covered2877 : Covered 2877 := addRow covered2876 count769 2741

theorem covered2878 : Covered 2878 := addRow covered2877 count103 2851

theorem covered2879 : Covered 2879 := addRow covered2878 count613 2767

theorem covered2880 : Covered 2880 := addRow covered2879 count83 2857

theorem covered2881 : Covered 2881 := addRow covered2880 count89 2857

theorem covered2882 : Covered 2882 := addRow covered2881 count97 2857

theorem covered2883 : Covered 2883 := addRow covered2882 count79 2861

theorem covered2884 : Covered 2884 := addRow covered2883 count587 2777

theorem covered2885 : Covered 2885 := addRow covered2884 count139 2851

theorem covered2886 : Covered 2886 := addRow covered2885 count149 2851

theorem covered2887 : Covered 2887 := addRow covered2886 count521 2789

theorem covered2888 : Covered 2888 := addRow covered2887 count1217 2689

theorem covered2889 : Covered 2889 := addRow covered2888 count163 2851

theorem covered2890 : Covered 2890 := addRow covered2889 count547 2789

theorem covered2891 : Covered 2891 := addRow covered2890 count557 2789

theorem covered2892 : Covered 2892 := addRow covered2891 count257 2837

theorem covered2893 : Covered 2893 := addRow covered2892 count281 2833

theorem covered2894 : Covered 2894 := addRow covered2893 count157 2857

theorem covered2895 : Covered 2895 := addRow covered2894 count139 2861

theorem covered2896 : Covered 2896 := addRow covered2895 count277 2837

theorem covered2897 : Covered 2897 := addRow covered2896 count61 2879

theorem covered2898 : Covered 2898 := addRow covered2897 count67 2879

theorem covered2899 : Covered 2899 := addRow covered2898 count743 2767

theorem covered2900 : Covered 2900 := addRow covered2899 count307 2837

theorem covered2901 : Covered 2901 := addRow covered2900 count229 2851

theorem covered2902 : Covered 2902 := addRow covered2901 count3407 2423

theorem covered2903 : Covered 2903 := addRow covered2902 count53 2887

theorem covered2904 : Covered 2904 := addRow covered2903 count59 2887

theorem covered2905 : Covered 2905 := addRow covered2904 count223 2857

theorem covered2906 : Covered 2906 := addRow covered2905 count67 2887

theorem covered2907 : Covered 2907 := addRow covered2906 count263 2851

theorem covered2908 : Covered 2908 := addRow covered2907 count643 2791

theorem covered2909 : Covered 2909 := addRow covered2908 count577 2803

theorem covered2910 : Covered 2910 := addRow covered2909 count467 2819

theorem covered2911 : Covered 2911 := addRow covered2910 count43 2897

theorem covered2912 : Covered 2912 := addRow covered2911 count233 2861

theorem covered2913 : Covered 2913 := addRow covered2912 count293 2851

theorem covered2914 : Covered 2914 := addRow covered2913 count103 2887

theorem covered2915 : Covered 2915 := addRow covered2914 count37 2903

theorem covered2916 : Covered 2916 := addRow covered2915 count367 2843

theorem covered2917 : Covered 2917 := addRow covered2916 count43 2903

theorem covered2918 : Covered 2918 := addRow covered2917 count127 2887

theorem covered2919 : Covered 2919 := addRow covered2918 count383 2843

theorem covered2920 : Covered 2920 := addRow covered2919 count31 2909

theorem covered2921 : Covered 2921 := addRow covered2920 count37 2909

theorem covered2922 : Covered 2922 := addRow covered2921 count283 2861

theorem covered2923 : Covered 2923 := addRow covered2922 count293 2861

theorem covered2924 : Covered 2924 := addRow covered2923 count103 2897

theorem covered2925 : Covered 2925 := addRow covered2924 count107 2897

theorem covered2926 : Covered 2926 := addRow covered2925 count23 2917

theorem covered2927 : Covered 2927 := addRow covered2926 count29 2917

theorem covered2928 : Covered 2928 := addRow covered2927 count97 2903

theorem covered2929 : Covered 2929 := addRow covered2928 count37 2917

theorem covered2930 : Covered 2930 := addRow covered2929 count2671 2543

theorem covered2931 : Covered 2931 := addRow covered2930 count193 2887

theorem covered2932 : Covered 2932 := addRow covered2931 count499 2837

theorem covered2933 : Covered 2933 := addRow covered2932 count13 2927

theorem covered2934 : Covered 2934 := addRow covered2933 count467 2843

theorem covered2935 : Covered 2935 := addRow covered2934 count19 2927

theorem covered2936 : Covered 2936 := addRow covered2935 count227 2887

theorem covered2937 : Covered 2937 := addRow covered2936 count769 2801

theorem covered2938 : Covered 2938 := addRow covered2937 count73 2917

theorem covered2939 : Covered 2939 := addRow covered2938 count503 2843

theorem covered2940 : Covered 2940 := addRow covered2939 count83 2917

theorem covered2941 : Covered 2941 := addRow covered2940 count521 2843

theorem covered2942 : Covered 2942 := addRow covered2941 count97 2917

theorem covered2943 : Covered 2943 := addRow covered2942 count7 2939

theorem covered2944 : Covered 2944 := addRow covered2943 count587 2837

theorem covered2945 : Covered 2945 := addRow covered2944 count1249 2741

theorem covered2946 : Covered 2946 := addRow covered2945 count191 2903

theorem covered2947 : Covered 2947 := addRow covered2946 count827 2803

theorem covered2948 : Covered 2948 := addRow covered2947 count73 2927

theorem covered2949 : Covered 2949 := addRow covered2948 count479 2857

theorem covered2950 : Covered 2950 := addRow covered2949 count211 2903

theorem covered2951 : Covered 2951 := addRow covered2950 count1231 2749

theorem covered2952 : Covered 2952 := addRow covered2951 count257 2897

theorem covered2953 : Covered 2953 := addRow covered2952 count601 2843

theorem covered2954 : Covered 2954 := addRow covered2953 count1567 2707

theorem covered2955 : Covered 2955 := addRow covered2954 count163 2917

theorem covered2956 : Covered 2956 := addRow covered2955 count241 2903

theorem covered2957 : Covered 2957 := addRow covered2956 count61 2939

theorem covered2958 : Covered 2958 := addRow covered2957 count353 2887

theorem covered2959 : Covered 2959 := addRow covered2958 count593 2851

theorem covered2960 : Covered 2960 := addRow covered2959 count643 2843

theorem covered2961 : Covered 2961 := addRow covered2960 count1283 2753

theorem covered2962 : Covered 2962 := addRow covered2961 count197 2917

theorem covered2963 : Covered 2963 := addRow covered2962 count577 2857

theorem covered2964 : Covered 2964 := addRow covered2963 count563 2861

theorem covered2965 : Covered 2965 := addRow covered2964 count37 2953

theorem covered2966 : Covered 2966 := addRow covered2965 count167 2927

theorem covered2967 : Covered 2967 := addRow covered2966 count229 2917

theorem covered2968 : Covered 2968 := addRow covered2967 count47 2953

theorem covered2969 : Covered 2969 := addRow covered2968 count359 2897

theorem covered2970 : Covered 2970 := addRow covered2969 count467 2879

theorem covered2971 : Covered 2971 := addRow covered2970 count43 2957

theorem covered2972 : Covered 2972 := addRow covered2971 count47 2957

theorem covered2973 : Covered 2973 := addRow covered2972 count887 2819

theorem covered2974 : Covered 2974 := addRow covered2973 count353 2903

theorem covered2975 : Covered 2975 := addRow covered2974 count37 2963

theorem covered2976 : Covered 2976 := addRow covered2975 count41 2963

theorem covered2977 : Covered 2977 := addRow covered2976 count809 2837

theorem covered2978 : Covered 2978 := addRow covered2977 count347 2909

theorem covered2979 : Covered 2979 := addRow covered2978 count19 2971

theorem covered2980 : Covered 2980 := addRow covered2979 count31 2969

theorem covered2981 : Covered 2981 := addRow covered2980 count29 2971

theorem covered2982 : Covered 2982 := addRow covered2981 count439 2897

theorem covered2983 : Covered 2983 := addRow covered2982 count1109 2797

theorem covered2984 : Covered 2984 := addRow covered2983 count127 2953

theorem covered2985 : Covered 2985 := addRow covered2984 count43 2971

theorem covered2986 : Covered 2986 := addRow covered2985 count1129 2797

theorem covered2987 : Covered 2987 := addRow covered2986 count433 2903

theorem covered2988 : Covered 2988 := addRow covered2987 count283 2927

theorem covered2989 : Covered 2989 := addRow covered2988 count443 2903

theorem covered2990 : Covered 2990 := addRow covered2989 count137 2957

theorem covered2991 : Covered 2991 := addRow covered2990 count887 2837

theorem covered2992 : Covered 2992 := addRow covered2991 count313 2927

theorem covered2993 : Covered 2993 := addRow covered2992 count863 2843

theorem covered2994 : Covered 2994 := addRow covered2993 count157 2957

theorem covered2995 : Covered 2995 := addRow covered2994 count131 2963

theorem covered2996 : Covered 2996 := addRow covered2995 count191 2953

theorem covered2997 : Covered 2997 := addRow covered2996 count193 2953

theorem covered2998 : Covered 2998 := addRow covered2997 count419 2917

theorem covered2999 : Covered 2999 := addRow covered2998 count151 2963

theorem covered3000 : Covered 3000 := addRow covered2999 count109 2971

end TwinPrimeWitness

theorem OMA.solution : OMA.R_oeis_a182662_R1.H1 := TwinPrimeWitness.covered3000
