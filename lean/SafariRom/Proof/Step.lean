import SafariRom.Proof.Reach

/-!
# One abstract step is sound: fetch, and the concrete fallback
-/

set_option linter.unusedSimpArgs false

namespace SafariRom.Sym

open Thumb Gba

section
variable {cx : ExCtx} {ρ : Nat → W} {rest : List Nat} {A : AState} {g : GState} {ram0 : Mem}

theorem get_holds (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw) (j : Fin 16) :
    (A.get j).Holds ρ (g.cpu.rv j) := by
  have hp := hc.pc; rw [hpc] at hp; simp only [AV.Holds] at hp
  unfold AState.get State.rv
  split
  · simp [hpc, AV.Holds, hp]
  · exact hc.regs j (by assumption)

theorem pc_eq (hc : Conc cx ρ rest A g ram0) {pcw : W} (hpc : A.pc = .val pcw) :
    g.cpu.r 15 = pcw := by
  have hp := hc.pc; rw [hpc] at hp; exact hp

theorem codeRegions_in_rom : ∀ p ∈ codeRegions, 0x08000000 ≤ p.1 ∧ p.1 + p.2 ≤ 0x09000000 := by
  decide

theorem allowed_of_code {a : W} (h : codeRegions.any (fun p => decide (p.1 ≤ a.toNat ∧ a.toNat + 2 ≤ p.1 + p.2)) = true) :
    allowed a = true := by
  simp only [allowed, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h ⊢
  obtain ⟨p, hp, h1, h2⟩ := h
  exact Or.inr ⟨p, hp, h1, by omega⟩

/-- Fetching through the footprint. -/
theorem fetch_fp (hrom : RomOK cx rom) {pcw : W} {p : Nat × Nat} (hp : p ∈ codeRegions)
    (h1 : p.1 ≤ pcw.toNat) (h2 : pcw.toNat + 2 ≤ p.1 + p.2) (heven : pcw.toNat % 2 = 0)
    (hhas : fpHas cx pcw.toNat 2 = true) :
    fetch rom pcw = some (rd16 (fpMem cx) pcw) := by
  obtain ⟨r1, r2⟩ := codeRegions_in_rom p hp
  have hrom' := fpMem_rom hrom (x := pcw.toNat) (n := 2) (Or.inr (Or.inl rfl)) (by omega) hhas
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, readN] at hrom'
  have hr16 : rd16 rom pcw = rd16 (fpMem cx) pcw := by
    have := congrArg (·.setWidth 16) hrom'
    simpa using this
  have hin : inRom pcw = true := inRom_of pcw (by omega)
  have hb : pcw.getLsbD 0 = false := by
    simp only [BitVec.getLsbD, Nat.testBit_zero, heven]; decide
  unfold fetch; rw [hin, hb]; simp [hr16]

/-! ## The concrete fallback -/

theorem mapM_pairs {l : List (Fin 16)} {f : Fin 16 → Option W} {vals : List (Fin 16 × W)}
    (h : l.mapM (fun j => (f j).map (j, ·)) = some vals) :
    ∀ j ∈ l, f j = some ((vals.find? (·.1 = j)).map (·.2) |>.getD 0) := by
  induction l generalizing vals with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some w =>
      cases hr : xs.mapM (fun j => (f j).map (j, ·)) with
      | none => simp [hfx, hr] at h
      | some vs =>
        simp [hfx, hr] at h
        subst h
        intro j hj
        by_cases hjx : j = x
        · subst hjx; simp [hfx]
        · simp only [List.mem_cons, hjx, false_or] at hj
          rw [ih hr j hj]
          simp [List.find?_cons, Ne.symm hjx, hjx]

theorem mapM_mem {α β : Type} {l : List α} {f : α → Option β} {outs : List β}
    (h : l.mapM f = some outs) {x : α} (hx : x ∈ l) : ∃ y ∈ outs, f x = some y := by
  induction l generalizing outs with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      cases hr : as.mapM f with
      | none => simp [hfa, hr] at h
      | some bs =>
        simp [hfa, hr] at h
        subst h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨b, List.mem_cons_self .., hfa⟩
        · obtain ⟨y, hy, hfy⟩ := ih hr hx
          exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

theorem mem_opts {o : Option Bool} {b : Bool} (h : ∀ c, o = some c → b = c) : b ∈ opts o := by
  cases o with
  | none => cases b <;> simp [opts]
  | some c => simp [opts, h c rfl]

theorem mem_completions (hc : Conc cx ρ rest A g ram0) :
    (g.cpu.n, g.cpu.z, g.cpu.c, g.cpu.v) ∈ completions A := by
  simp only [completions, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  exact ⟨_, mem_opts hc.n, _, mem_opts hc.z, _, mem_opts hc.c, _, mem_opts hc.v, rfl, rfl, rfl, rfl⟩

theorem joinW_val {ws : List W} {w : W} (h : joinW ws = .val w) : ∀ x ∈ ws, x = w := by
  unfold joinW at h
  split at h
  · rename_i a rest
    split at h
    · rename_i hall; simp only [AV.val.injEq] at h; subst h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · simpa using List.all_eq_true.mp hall x hx
    · simp at h
  · simp at h

theorem joinW_holds {ws : List W} {x : W} (hx : x ∈ ws) : (joinW ws).Holds ρ x := by
  cases h : joinW ws with
  | val w => simp only [AV.Holds]; exact joinW_val h x hx
  | _ => unfold joinW at h; split at h <;> (try split at h) <;> simp_all [AV.Holds]

theorem joinB_some {bs : List Bool} {b x : Bool} (h : joinB bs = some b) (hx : x ∈ bs) : x = b := by
  unfold joinB at h
  split at h
  · rename_i a rest
    split at h
    · rename_i hall; simp only [Option.some.injEq] at h; subst h
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · simpa using List.all_eq_true.mp hall x hx
    · simp at h
  · simp at h

theorem foldl_set_regs (Wr : List (Fin 16)) (f : Fin 16 → AV) (A : AState) (j : Fin 16) :
    (Wr.foldl (fun B k => B.set k (f k)) A).regs j = if j ∈ Wr then f j else A.regs j := by
  induction Wr generalizing A with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldl_cons, ih]
    by_cases h1 : j ∈ ks
    · simp [h1]
    · by_cases h2 : j = k
      · subst h2; simp [h1, AState.set]
      · simp [h1, h2, AState.set]

theorem foldl_set_other (Wr : List (Fin 16)) (f : Fin 16 → AV) (A : AState) :
    let B := Wr.foldl (fun B k => B.set k (f k)) A
    B.pc = A.pc ∧ B.n = A.n ∧ B.z = A.z ∧ B.c = A.c ∧ B.v = A.v ∧ B.cells = A.cells ∧
      B.ws = A.ws ∧ B.draws = A.draws := by
  induction Wr generalizing A with
  | nil => simp
  | cons k ks ih => simpa [List.foldl_cons, AState.set] using ih (A.set k (f k))

/-- `exec` agrees on what the fallback observes, across configurations (except
`mul`'s carry). -/
theorem exec_obs (cfg cfg' : Cfg) (rom rom' : Mem) (s t : State) (i : Instr)
    (hi : nonMem i = true) (hr : ∀ j ∈ regsRead i, s.r j = t.r j) (hpc : s.r 15 = t.r 15)
    (hn : s.n = t.n) (hz : s.z = t.z) (hc : s.c = t.c) (hv : s.v = t.v)
    {t' : State} (ht : exec cfg' rom' t i = .ok t') :
    ∃ s', exec cfg rom s i = .ok s' ∧ s'.r 15 = t'.r 15 ∧ (∀ j ∈ regsWritten i, s'.r j = t'.r j) ∧
      s'.n = t'.n ∧ s'.z = t'.z ∧ (isMul i = false → s'.c = t'.c) ∧ s'.v = t'.v := by
  by_cases hm : isMul i = true
  · -- mul: computed directly
    cases i with
    | alu op rd rs =>
      cases op <;> simp [isMul] at hm
      simp only [regsRead, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq,
        List.not_mem_nil, imp_false, and_true] at hr
      simp only [exec, StepResult.ok.injEq] at ht ⊢; subst ht
      refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp_all [State.rv, State.pc, regsWritten, isMul]
    | _ => simp [isMul] at hm
  · have hm' : isMul i = false := by simpa using hm
    have e1 := exec_indep cfg cfg' rom rom' s i hi hm'
    have hl := exec_local cfg' rom' s t i hi hr hpc hn hz hc hv
    rw [ht] at hl
    rw [e1]
    cases he : exec cfg' rom' s i with
    | ok s' =>
      rw [he] at hl
      simp only [obsR, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨h15, hn', hz', hc', hv', hW⟩ := hl
      refine ⟨s', rfl, h15, ?_, hn', hz', fun _ => hc', hv'⟩
      intro j hj
      have := congrArg (fun l => l[(regsWritten i).idxOf j]?) hW
      simp only [List.getElem?_map] at this
      have hlt : (regsWritten i).idxOf j < (regsWritten i).length := List.idxOf_lt_length_iff.mpr hj
      rw [List.getElem?_eq_getElem hlt] at this
      simpa [List.getElem_idxOf] using this
    | _ => rw [he] at hl; simp [obsR] at hl

theorem concreteStep_sound (cfg : Cfg) (rom : Mem) (hc : Conc cx ρ rest A g ram0) {pcw : W}
    (hpc : A.pc = .val pcw) {i : Instr} (hi : nonMem i = true) {B : AState}
    (h : concreteStep A pcw i = some B) :
    ∃ s', exec cfg rom g.cpu i = .ok s' ∧ Conc cx ρ rest B ⟨s', g.draws, g.calls⟩ ram0 := by
  have hp15 := pc_eq hc hpc
  unfold concreteStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨vals, hvals, h⟩ := h
  obtain ⟨outs, houts, h⟩ := h
  obtain ⟨s₀, hs₀, h⟩ := h
  split at h
  · simp at h
  rename_i hall
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hall
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  have hv := mapM_pairs hvals
  -- the completion matching the concrete flags
  obtain ⟨t', ht'mem, ht'⟩ := mapM_mem houts (mem_completions hc)
  simp only at ht'
  split at ht'
  · rename_i t'' heq
    simp only [Option.some.injEq] at ht'
    subst ht'
    have hmemT : ∀ {β : Type} (f : State → β), f t'' ∈ outs.map f :=
      fun f => List.mem_map.mpr ⟨t'', ht'mem, rfl⟩
    -- the concrete state agrees with the fallback's on the read registers
    have hr : ∀ j ∈ regsRead i, g.cpu.r j = (mkState (fun j => ((vals.find? (·.1 = j)).map (·.2)).getD 0)
        pcw g.cpu.n g.cpu.z g.cpu.c g.cpu.v).r j := by
      intro j hj
      have hvj := hv j hj
      simp only [mkState]
      split
      · rename_i hj15; rw [hj15]; exact hp15
      · rename_i hj15
        have hh := hc.regs j hj15
        simp only [valOf, AState.get, hj15, ite_false] at hvj
        split at hvj
        · rename_i w hw; simp only [Option.some.injEq] at hvj
          rw [hw] at hh; simp only [AV.Holds] at hh; rw [hh, hvj]
        · simp at hvj
    obtain ⟨s', hs', h15, hW, hn, hz, hcc, hvv⟩ :=
      exec_obs cfg cfg0 rom (fun _ => 0) g.cpu _ i hi hr (by simp [mkState, hp15]) rfl rfl rfl rfl heq
    obtain ⟨hfr, hram⟩ := exec_frame cfg rom g.cpu s' i hi hs'
    obtain ⟨-, -, -, -, -, hcells, hws, hdraws⟩ :=
      foldl_set_other (regsWritten i) (fun j => joinW (outs.map (·.r j))) A
    refine ⟨s', hs', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j hj
      simp only [foldl_set_regs]
      split
      · rename_i hjW; rw [hW j hjW]
        exact joinW_holds (hmemT (·.r j))
      · rename_i hjW; rw [hfr j hjW hj]; exact hc.regs j hj
    · simp only [AV.Holds]
      rw [h15]
      simpa using List.all_eq_true.mp hall t'' ht'mem
    · intro b hb; rw [hn]; exact joinB_some hb (hmemT (·.n))
    · intro b hb; rw [hz]; exact joinB_some hb (hmemT (·.z))
    · intro b hb
      split at hb
      · simp at hb
      · rename_i hmul
        rw [hcc (by simpa using hmul)]
        exact joinB_some hb (hmemT (·.c))
    · intro b hb; rw [hvv]; exact joinB_some hb (hmemT (·.v))
    · intro c hcm
      simp only [hcells] at hcm
      rw [hram]; exact hc.cells c hcm
    · simp only [hdraws]; exact hc.draws
    · intro a ha
      simp only [hws] at ha
      rw [hram]; exact hc.frame a ha
  · simp at ht'

end

end SafariRom.Sym
