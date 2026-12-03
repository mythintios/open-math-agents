import OMAReductions.R_oeis_a179481_R1

/-! Certify first returns by following the defining map. For a composite at a
given position the second table names an earlier position of at least its period. -/

open OMA.S_oeis_a179481

private def strip : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => if x % 2 = 0 then strip k (x/2) else x

private theorem strip_sound (k x : ℕ) (hx : x < 2^k) : strip k x = oddPart x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    simp [strip, oddPart]
  | succ k ih =>
    rw [pow_succ] at hx
    rw [strip]
    split
    next he =>
      rw [ih (x/2) (by omega)]
      have h := Nat.ordCompl_mul 2 (x/2) 2
      change oddPart (2*(x/2)) = oddPart 2 * oddPart (x/2) at h
      have htwo : oddPart 2 = 1 := by norm_num [oddPart, Nat.Prime.factorization_self Nat.prime_two]
      rw [htwo, one_mul, show 2*(x/2) = x by omega] at h
      exact h.symm
    next he =>
      have hnd : ¬2 ∣ x := by omega
      simp [oddPart, Nat.factorization_eq_zero_of_not_dvd hnd]

private def step (n x : ℕ) := strip 10 (2*n-1-x)

private theorem step_sound {n : ℕ} (h : n ≤ 500) : step n = f n := by
  funext x
  apply strip_sound
  change 2*n-1-x < 1024
  omega

private def walk (g : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, x => g x == 1
  | t+1, x => let y := g x; y != 1 && walk g t y

private def firstReturn (g : ℕ → ℕ) (x : ℕ) : ℕ → Bool
  | 0 => false
  | t+1 => walk g t x

private theorem firstReturn_sound (g : ℕ → ℕ) (t x : ℕ)
    (h : firstReturn g x t = true) :
    0 < t ∧ g^[t] x = 1 ∧ ∀ j, 0 < j → g^[j] x = 1 → t ≤ j := by
  match t with
  | 0 => simp [firstReturn] at h
  | 1 =>
    simp [firstReturn, walk] at h
    exact ⟨by decide, by simpa using h, fun _ hj _ => hj⟩
  | t + 2 =>
    change (g x != 1 && firstReturn g (g x) (t+1)) = true at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨_, hr, hm⟩ := firstReturn_sound g (t+1) (g x) h.2
    refine ⟨by omega, Function.iterate_succ_apply g (t+1) x |>.trans hr, ?_⟩
    intro j hj he
    cases j with
    | zero => omega
    | succ i =>
      rw [Function.iterate_succ_apply] at he
      have hi : 0 < i := by
        by_contra! hz
        have : i = 0 := by omega
        subst i
        exact h.1 he
      have := hm i hi he
      omega

private theorem period_of_certificate {n t : ℕ} (h : firstReturn (f n) 1 t = true) :
    per n = t := by
  obtain ⟨ht, he, hm⟩ := firstReturn_sound (f n) t 1 h
  let S : Set ℕ := {p | 0 < p ∧ (f n)^[p] 1 = 1}
  have hmem : t ∈ S := ⟨ht, he⟩
  change sInf S = t
  exact le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨t,hmem⟩ (fun j hj => hm j hj.1 hj.2))

-- Nine-bit entries hold the first-return times and earlier record positions.
private def PeriodAt (n : ℕ) : ℕ :=
  (0xe26b1806f82611862f6070e8ea1e200b440f2151549c6a232f81e9e083b428727594868104d108d63215b48324861070c6284b38c5e161c1187cb26711410de1c37430926da58283e611104ad80e35cc6106ab182ea61283d96d216298a83267b3c0cce668103aa24310cba86210c0445e63870222e41314127e12168200a60820b6ae07040aa385e87012bc4f10442ba0810c9a2c1e870f23a0f83834b43b080342258a585010578681c8a060cc3e280780c6616549680e2212268200a52a9408825184086a2060c4126a150305e121005cfa0e3126c520a4ca284c98370441496310283e621624c04823d0c8426e2f06c7e1a01a34242a45840207e0e224065a439a8526a058b4fc120e20c72563919802023f938267e2909c5c200d1ec467a0a0880a782716822180f1d40c74398901a0407028664a0b1bc2c223104026120e0782446349a43e522b0885e5a1b0785a08059383a2c3083438600317c2a322e9383c5c07074aa5a0511826142b95c284a010380c42060143810068982a46278104a4e1905c1a320b1082a3a24868421e0805422100982004442182812421504002021b02c2210150a4063c130b81c10078e43c10060280c0c110d42222018a81a32188182e30050500e1e168b41a1e1580c4e2a040a4181a06828180612858061e0b08c1e120308402020c828360c020580a120486c081a0c824161202018080e010541a140702804120504402020783c060a06810140c0300c0606048180202038140a060101402020180c0202008040000 >>> (9*n)) % 512

private def Earlier (n : ℕ) : ℕ :=
  (0x1f0f87c3e1ecf67b3d9e4f2793c9e4f2793c9daed76bb5daed76bb5daed75fafd7e371b8dc6e371b8dc6e371b8dc6e371b8dc6e36f379bcde6f379bcde6f379badd6df6fb7d86c361b0d86c361aed76af57abd269349a4d2693499ecf67b3d9ecf673399bc7e3f1f8fc7e3f1f8fc7e3f1f8fc562b158ac560f0783c1e0f0783bddeef77bbddeef77bbc5e2f174ba5d2e968b45a2d168b45a2d168b45a2d163b1d8ec763afd7ebf5fa9d4ea753a9d4ea753a9d4ea753a552a954aa552a954aa551e8f47a251289369b4da6d369b4da6d369b4da6d369b4ce6733984c2612c964b259269349a4d269346a351a8d46a351a8d46a351a8d45e2f178944a25128943e1f0f8341a0d068341a0d06833fdfeff7fbfdfeff7e3f1f8f67b3d9ecf67b3d1e8f0783c1e0ea753a9d4ea753a1d0e76f379bcde6f379bcde6f349a4d269349a4d269349a4d26930d86c361b0d86c361b0d86c361b0d86c36030180be5f2ed76bb5c2e170b45a2d168ae572b95cae5727d3e9f4fa7d3e9f4fa7d3e9f4fa7d3e9f4e271389349a4d269349a4d26934422110884422110884422110874221108783c1e0f0783c1e0f0783c1e0f072391c8e472391a8d46a351a8d46a35190c86432190c86330180c05a2d168b45a2d15cae572a150a8522912c964b2592c964b231188c46231088442210d86c361b0d86c361b0d86c361b0d06833150a8542a150a8542a150a05024120904822110783c1e0f06c361b0c06030130984c26130783c1e0f06030180a050180c06030100802010040000 >>> (9*n)) % 512

private def row (n : ℕ) : Bool :=
  if n < 2 || 500 < n then true else
    firstReturn (step n) 1 (PeriodAt n) &&
      (decide (2*n-1).Prime ||
       decide (2 ≤ Earlier n ∧ Earlier n < n ∧ PeriodAt n ≤ PeriodAt (Earlier n)))

-- Separate blocks keep each kernel check small.
private theorem block0 : ∀ j : Fin 10, row (10*0+j.val) = true := by decide +kernel
private theorem block1 : ∀ j : Fin 10, row (10*1+j.val) = true := by decide +kernel
private theorem block2 : ∀ j : Fin 10, row (10*2+j.val) = true := by decide +kernel
private theorem block3 : ∀ j : Fin 10, row (10*3+j.val) = true := by decide +kernel
private theorem block4 : ∀ j : Fin 10, row (10*4+j.val) = true := by decide +kernel
private theorem block5 : ∀ j : Fin 10, row (10*5+j.val) = true := by decide +kernel
private theorem block6 : ∀ j : Fin 10, row (10*6+j.val) = true := by decide +kernel
private theorem block7 : ∀ j : Fin 10, row (10*7+j.val) = true := by decide +kernel
private theorem block8 : ∀ j : Fin 10, row (10*8+j.val) = true := by decide +kernel
private theorem block9 : ∀ j : Fin 10, row (10*9+j.val) = true := by decide +kernel
private theorem block10 : ∀ j : Fin 10, row (10*10+j.val) = true := by decide +kernel
private theorem block11 : ∀ j : Fin 10, row (10*11+j.val) = true := by decide +kernel
private theorem block12 : ∀ j : Fin 10, row (10*12+j.val) = true := by decide +kernel
private theorem block13 : ∀ j : Fin 10, row (10*13+j.val) = true := by decide +kernel
private theorem block14 : ∀ j : Fin 10, row (10*14+j.val) = true := by decide +kernel
private theorem block15 : ∀ j : Fin 10, row (10*15+j.val) = true := by decide +kernel
private theorem block16 : ∀ j : Fin 10, row (10*16+j.val) = true := by decide +kernel
private theorem block17 : ∀ j : Fin 10, row (10*17+j.val) = true := by decide +kernel
private theorem block18 : ∀ j : Fin 10, row (10*18+j.val) = true := by decide +kernel
private theorem block19 : ∀ j : Fin 10, row (10*19+j.val) = true := by decide +kernel
private theorem block20 : ∀ j : Fin 10, row (10*20+j.val) = true := by decide +kernel
private theorem block21 : ∀ j : Fin 10, row (10*21+j.val) = true := by decide +kernel
private theorem block22 : ∀ j : Fin 10, row (10*22+j.val) = true := by decide +kernel
private theorem block23 : ∀ j : Fin 10, row (10*23+j.val) = true := by decide +kernel
private theorem block24 : ∀ j : Fin 10, row (10*24+j.val) = true := by decide +kernel
private theorem block25 : ∀ j : Fin 10, row (10*25+j.val) = true := by decide +kernel
private theorem block26 : ∀ j : Fin 10, row (10*26+j.val) = true := by decide +kernel
private theorem block27 : ∀ j : Fin 10, row (10*27+j.val) = true := by decide +kernel
private theorem block28 : ∀ j : Fin 10, row (10*28+j.val) = true := by decide +kernel
private theorem block29 : ∀ j : Fin 10, row (10*29+j.val) = true := by decide +kernel
private theorem block30 : ∀ j : Fin 10, row (10*30+j.val) = true := by decide +kernel
private theorem block31 : ∀ j : Fin 10, row (10*31+j.val) = true := by decide +kernel
private theorem block32 : ∀ j : Fin 10, row (10*32+j.val) = true := by decide +kernel
private theorem block33 : ∀ j : Fin 10, row (10*33+j.val) = true := by decide +kernel
private theorem block34 : ∀ j : Fin 10, row (10*34+j.val) = true := by decide +kernel
private theorem block35 : ∀ j : Fin 10, row (10*35+j.val) = true := by decide +kernel
private theorem block36 : ∀ j : Fin 10, row (10*36+j.val) = true := by decide +kernel
private theorem block37 : ∀ j : Fin 10, row (10*37+j.val) = true := by decide +kernel
private theorem block38 : ∀ j : Fin 10, row (10*38+j.val) = true := by decide +kernel
private theorem block39 : ∀ j : Fin 10, row (10*39+j.val) = true := by decide +kernel
private theorem block40 : ∀ j : Fin 10, row (10*40+j.val) = true := by decide +kernel
private theorem block41 : ∀ j : Fin 10, row (10*41+j.val) = true := by decide +kernel
private theorem block42 : ∀ j : Fin 10, row (10*42+j.val) = true := by decide +kernel
private theorem block43 : ∀ j : Fin 10, row (10*43+j.val) = true := by decide +kernel
private theorem block44 : ∀ j : Fin 10, row (10*44+j.val) = true := by decide +kernel
private theorem block45 : ∀ j : Fin 10, row (10*45+j.val) = true := by decide +kernel
private theorem block46 : ∀ j : Fin 10, row (10*46+j.val) = true := by decide +kernel
private theorem block47 : ∀ j : Fin 10, row (10*47+j.val) = true := by decide +kernel
private theorem block48 : ∀ j : Fin 10, row (10*48+j.val) = true := by decide +kernel
private theorem block49 : ∀ j : Fin 10, row (10*49+j.val) = true := by decide +kernel
private theorem block50 : ∀ j : Fin 10, row (10*50+j.val) = true := by decide +kernel

private theorem rows (n : ℕ) (hn : n ≤ 500) : row n = true := by
  let b := n / 10
  let i : Fin 10 := ⟨n % 10, by omega⟩
  have h : n = 10*b + i.val := by dsimp [b,i]; omega
  have hb : b ≤ 50 := by dsimp [b]; omega
  rw [h]
  clear h
  generalize b = q at hb ⊢
  interval_cases q
  · exact block0 i
  · exact block1 i
  · exact block2 i
  · exact block3 i
  · exact block4 i
  · exact block5 i
  · exact block6 i
  · exact block7 i
  · exact block8 i
  · exact block9 i
  · exact block10 i
  · exact block11 i
  · exact block12 i
  · exact block13 i
  · exact block14 i
  · exact block15 i
  · exact block16 i
  · exact block17 i
  · exact block18 i
  · exact block19 i
  · exact block20 i
  · exact block21 i
  · exact block22 i
  · exact block23 i
  · exact block24 i
  · exact block25 i
  · exact block26 i
  · exact block27 i
  · exact block28 i
  · exact block29 i
  · exact block30 i
  · exact block31 i
  · exact block32 i
  · exact block33 i
  · exact block34 i
  · exact block35 i
  · exact block36 i
  · exact block37 i
  · exact block38 i
  · exact block39 i
  · exact block40 i
  · exact block41 i
  · exact block42 i
  · exact block43 i
  · exact block44 i
  · exact block45 i
  · exact block46 i
  · exact block47 i
  · exact block48 i
  · exact block49 i
  · exact block50 i

theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := by
  intro n hn hmax record
  have certified (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 500) :
      firstReturn (f m) 1 (PeriodAt m) = true ∧
      ((2*m-1).Prime ∨ (2 ≤ Earlier m ∧ Earlier m < m ∧ PeriodAt m ≤ PeriodAt (Earlier m))) := by
    have hr := rows m hm'
    simpa [row, Nat.not_lt.mpr hm, Nat.not_lt.mpr hm', step_sound hm'] using hr
  obtain ⟨hc, hp | ⟨ha,hb,hle⟩⟩ := certified n hn hmax
  · exact hp
  · have hprev := (certified (Earlier n) ha (by omega)).1
    have hlt := record (Earlier n) ha hb
    rw [period_of_certificate hprev, period_of_certificate hc] at hlt
    omega
