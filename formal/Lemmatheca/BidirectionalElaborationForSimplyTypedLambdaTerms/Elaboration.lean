import Lemmatheca.TypeCheckingAnnotatedSimplyTypedLambdaTerms.Basic
import Lemmatheca.PropositionsAsTypesForImplicationalLogic.Correspondence

/-! Two-mode elaboration into the existing annotated raw arrow calculus. -/
namespace Lemmatheca.TypeTheory.STLC.Bidirectional

mutual
  /-- Synthesis has variables, applications and explicitly ascribed checked expressions. -/
  inductive Syn where
    | var : Nat → Syn
    | app : Syn → Chk → Syn
    | ann : Chk → Ty → Syn

  /-- A lambda is checked; a synthesized expression enters checking by embedding. -/
  inductive Chk where
    | lam : Chk → Chk
    | emb : Syn → Chk
end

mutual
  def synSize : Syn → Nat
    | .var _ => 1
    | .app s c => 1 + synSize s + chkSize c
    | .ann c _ => 1 + chkSize c

  def chkSize : Chk → Nat
    | .lam c => 1 + chkSize c
    | .emb s => 1 + synSize s
end

theorem app_function_smaller (s : Syn) (c : Chk) :
    synSize s < synSize (.app s c) := by
  simp only [synSize]
  omega

theorem app_argument_smaller (s : Syn) (c : Chk) :
    chkSize c < synSize (.app s c) := by
  simp only [synSize]
  omega

theorem ascription_child_smaller (c : Chk) (A : Ty) :
    chkSize c < synSize (.ann c A) := by
  simp only [synSize]
  omega

theorem lambda_body_smaller (c : Chk) :
    chkSize c < chkSize (.lam c) := by
  simp only [chkSize]
  omega

theorem embedding_child_smaller (s : Syn) :
    synSize s < chkSize (.emb s) := by
  simp only [chkSize]
  omega

mutual
  /-- The output is the literal old Raw tree, not a separate typed representation. -/
  inductive Synth : Ctx → Syn → Ty → Raw → Prop where
    | var {Γ : Ctx} {i : Nat} {A : Ty} :
        Lookup Γ i A → Synth Γ (.var i) A (.var i)
    | app {Γ : Ctx} {s : Syn} {c : Chk} {D B : Ty} {f u : Raw} :
        Synth Γ s (.arrow D B) f → Checks Γ c D u →
          Synth Γ (.app s c) B (.app f u)
    | ann {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw} :
        Checks Γ c A t → Synth Γ (.ann c A) A t

  inductive Checks : Ctx → Chk → Ty → Raw → Prop where
    | lam {Γ : Ctx} {c : Chk} {D B : Ty} {t : Raw} :
        Checks (D :: Γ) c B t → Checks Γ (.lam c) (.arrow D B) (.lam D t)
    | emb {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw} :
        Synth Γ s A t → Checks Γ (.emb s) A t
end

mutual
  /-- Synthesize a type and its exact elaborated annotated term, or report failure. -/
  def synth (Γ : Ctx) : Syn → Option (Ty × Raw)
    | .var i => (Γ[i]?).map (fun A => (A, .var i))
    | .app s c =>
        match synth Γ s with
        | some (.arrow D B, f) => (check Γ c D).map (fun u => (B, .app f u))
        | _ => none
    | .ann c A => (check Γ c A).map (fun t => (A, t))

  /-- Only checking a lambda inserts a binder annotation, from the expected domain. -/
  def check (Γ : Ctx) : Chk → Ty → Option Raw
    | .lam c, .arrow D B => (check (D :: Γ) c B).map (Raw.lam D)
    | .lam _, .atom _ => none
    | .emb s, A =>
        match synth Γ s with
        | some (B, t) => if B = A then some t else none
        | none => none
end

mutual
theorem synth_sound {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : synth Γ s = some (A, t)) : Synth Γ s A t := by
  cases s with
  | var i =>
    cases hi : Γ[i]? with
    | none => simp [synth, hi] at h
    | some B =>
      have hp : (B, Raw.var i) = (A, t) := by simpa [synth, hi] using h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Synth.var hi
  | app s c =>
    cases hs : synth Γ s with
    | none => simp [synth, hs] at h
    | some out =>
      rcases out with ⟨T, f⟩
      cases T with
      | atom i => simp [synth, hs] at h
      | arrow D B =>
        cases hc : check Γ c D with
        | none => simp [synth, hs, hc] at h
        | some u =>
          have hp : (B, Raw.app f u) = (A, t) := by simpa [synth, hs, hc] using h
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
          exact Synth.app (synth_sound hs) (check_sound hc)
  | ann c B =>
    cases hc : check Γ c B with
    | none => simp [synth, hc] at h
    | some u =>
      have hp : (B, u) = (A, t) := by simpa [synth, hc] using h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact Synth.ann (check_sound hc)

theorem check_sound {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : check Γ c A = some t) : Checks Γ c A t := by
  cases c with
  | lam c =>
    cases A with
    | atom i => simp [check] at h
    | arrow D B =>
      cases hc : check (D :: Γ) c B with
      | none => simp [check, hc] at h
      | some u =>
        have ht : Raw.lam D u = t := by simpa [check, hc] using h
        subst t
        exact Checks.lam (check_sound hc)
  | emb s =>
    cases hs : synth Γ s with
    | none => simp [check, hs] at h
    | some out =>
      rcases out with ⟨B, u⟩
      by_cases hBA : B = A
      · subst B
        have ht : u = t := by simpa [check, hs] using h
        subst t
        exact Checks.emb (synth_sound hs)
      · simp [check, hs, hBA] at h
end

mutual
theorem synth_complete {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : Synth Γ s A t) : synth Γ s = some (A, t) := by
  cases h with
  | var hi => simp [synth, Lookup] at *; assumption
  | app hf hu => simp [synth, synth_complete hf, check_complete hu]
  | ann hc => simp [synth, check_complete hc]

theorem check_complete {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : Checks Γ c A t) : check Γ c A = some t := by
  cases h with
  | lam hc => simp [check, check_complete hc]
  | emb hs => simp [check, synth_complete hs]
end

theorem synth_eq_some_iff (Γ : Ctx) (s : Syn) (A : Ty) (t : Raw) :
    synth Γ s = some (A, t) ↔ Synth Γ s A t := by
  exact ⟨synth_sound, synth_complete⟩

theorem check_eq_some_iff (Γ : Ctx) (c : Chk) (A : Ty) (t : Raw) :
    check Γ c A = some t ↔ Checks Γ c A t := by
  exact ⟨check_sound, check_complete⟩

theorem synth_eq_none_iff (Γ : Ctx) (s : Syn) :
    synth Γ s = none ↔ ¬ ∃ A t, Synth Γ s A t := by
  constructor
  · intro h ⟨A, t, ht⟩
    have hs := synth_complete ht
    rw [h] at hs
    cases hs
  · intro h
    cases hs : synth Γ s with
    | none => rfl
    | some out =>
      rcases out with ⟨A, t⟩
      exact False.elim (h ⟨A, t, synth_sound hs⟩)

theorem check_eq_none_iff (Γ : Ctx) (c : Chk) (A : Ty) :
    check Γ c A = none ↔ ¬ ∃ t, Checks Γ c A t := by
  constructor
  · intro h ⟨t, ht⟩
    have hc := check_complete ht
    rw [h] at hc
    cases hc
  · intro h
    cases hc : check Γ c A with
    | none => rfl
    | some t => exact False.elim (h ⟨t, check_sound hc⟩)

theorem synth_deterministic {Γ : Ctx} {s : Syn} {A B : Ty} {t u : Raw}
    (ht : Synth Γ s A t) (hu : Synth Γ s B u) : A = B ∧ t = u := by
  exact Prod.mk.inj (Option.some.inj ((synth_complete ht).symm.trans (synth_complete hu)))

theorem check_deterministic {Γ : Ctx} {c : Chk} {A : Ty} {t u : Raw}
    (ht : Checks Γ c A t) (hu : Checks Γ c A u) : t = u := by
  exact Option.some.inj ((check_complete ht).symm.trans (check_complete hu))

mutual
theorem synth_typing {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : Synth Γ s A t) : HasType Γ t A := by
  cases h with
  | var hi => exact HasType.var hi
  | app hf hu => exact HasType.app (synth_typing hf) (check_typing hu)
  | ann hc => exact check_typing hc

theorem check_typing {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : Checks Γ c A t) : HasType Γ t A := by
  cases h with
  | lam hc => exact HasType.lam (check_typing hc)
  | emb hs => exact synth_typing hs
end

/-- Erasure uses a common unannotated tree, not the annotated Raw syntax. -/
inductive Shape where
  | var : Nat → Shape
  | lam : Shape → Shape
  | app : Shape → Shape → Shape
  deriving DecidableEq, Repr

mutual
  def eraseSyn : Syn → Shape
    | .var i => .var i
    | .app s c => .app (eraseSyn s) (eraseChk c)
    | .ann c _ => eraseChk c

  def eraseChk : Chk → Shape
    | .lam c => .lam (eraseChk c)
    | .emb s => eraseSyn s
end

def eraseRaw : Raw → Shape
  | .var i => .var i
  | .lam _ t => .lam (eraseRaw t)
  | .app f u => .app (eraseRaw f) (eraseRaw u)

mutual
theorem synth_shape {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : Synth Γ s A t) : eraseRaw t = eraseSyn s := by
  cases h with
  | var hi => rfl
  | app hf hu => simp only [eraseRaw, eraseSyn, synth_shape hf, check_shape hu]
  | ann hc => exact check_shape hc

theorem check_shape {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : Checks Γ c A t) : eraseRaw t = eraseChk c := by
  cases h with
  | lam hc => simp only [eraseRaw, eraseChk, check_shape hc]
  | emb hs => exact synth_shape hs
end

/-- Existential induction in Prop, using the supplied typing derivation. -/
theorem annotated_coverage {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType Γ t A) :
    (∃ s, Synth Γ s A t) ∧ (∃ c, Checks Γ c A t) := by
  induction h with
  | var hi =>
    exact ⟨⟨.var _, .var hi⟩, ⟨.emb (.var _), .emb (.var hi)⟩⟩
  | lam h ih =>
    obtain ⟨c, hc⟩ := ih.2
    exact ⟨⟨.ann (.lam c) _, .ann (.lam hc)⟩, ⟨.lam c, .lam hc⟩⟩
  | app hf hu ihf ihu =>
    obtain ⟨s, hs⟩ := ihf.1
    obtain ⟨c, hc⟩ := ihu.2
    exact ⟨⟨.app s c, .app hs hc⟩, ⟨.emb (.app s c), .emb (.app hs hc)⟩⟩

theorem synth_infer {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : synth Γ s = some (A, t)) : infer Γ t = some A := by
  exact infer_complete (synth_typing (synth_sound h))

theorem check_infer {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : check Γ c A = some t) : infer Γ t = some A := by
  exact infer_complete (check_typing (check_sound h))

theorem synth_deduction {Γ : Ctx} {s : Syn} {A : Ty} {t : Raw}
    (h : synth Γ s = some (A, t)) :
    ∃ d : Implicational.Deduction Γ A, Implicational.readback d = t := by
  exact Implicational.correspondence.mp (synth_typing (synth_sound h))

theorem check_deduction {Γ : Ctx} {c : Chk} {A : Ty} {t : Raw}
    (h : check Γ c A = some t) :
    ∃ d : Implicational.Deduction Γ A, Implicational.readback d = t := by
  exact Implicational.correspondence.mp (check_typing (check_sound h))

end Lemmatheca.TypeTheory.STLC.Bidirectional
