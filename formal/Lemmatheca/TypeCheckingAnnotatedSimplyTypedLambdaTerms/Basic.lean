import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Basic

/-! Structural synthesis and checking for the existing annotated raw STLC. -/
namespace Lemmatheca.TypeTheory.STLC

def Typable (Γ : Ctx) (t : Raw) : Prop := ∃ A, HasType Γ t A

/-- The context may grow, but every recursive call uses a smaller term. -/
def infer (Γ : Ctx) : Raw → Option Ty
  | .var i => Γ[i]?
  | .lam A t => (infer (A :: Γ) t).map (Ty.arrow A)
  | .app f u =>
      match infer Γ f with
      | some (.arrow A B) => if infer Γ u = some A then some B else none
      | _ => none

theorem infer_app_eq_some_iff (Γ : Ctx) (f u : Raw) (B : Ty) :
    infer Γ (.app f u) = some B ↔
      ∃ A, infer Γ f = some (.arrow A B) ∧ infer Γ u = some A := by
  cases hf : infer Γ f with
  | none => simp [infer, hf]
  | some T =>
    cases T with
    | atom i => simp [infer, hf]
    | arrow A C =>
      by_cases hu : infer Γ u = some A
      · simp [infer, hf, hu, eq_comm]
      · simp [infer, hf, hu, Ne.symm hu, eq_comm]

theorem infer_sound {Γ : Ctx} {t : Raw} {A : Ty}
    (h : infer Γ t = some A) : HasType Γ t A := by
  induction t generalizing Γ A with
  | var i => exact HasType.var h
  | lam D t ih =>
    cases ht : infer (D :: Γ) t with
    | none => simp [infer, ht] at h
    | some B =>
      have hA : Ty.arrow D B = A := by simpa [infer, ht] using h
      subst A
      exact HasType.lam (ih ht)
  | app f u ihf ihu =>
    obtain ⟨D, hf, hu⟩ := (infer_app_eq_some_iff Γ f u A).mp h
    exact HasType.app (ihf hf) (ihu hu)

theorem infer_complete {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType Γ t A) : infer Γ t = some A := by
  induction h with
  | var h => exact h
  | lam h ih => simp [infer, ih]
  | app hf hu ihf ihu => simp [infer, ihf, ihu]

theorem infer_eq_some_iff (Γ : Ctx) (t : Raw) (A : Ty) :
    infer Γ t = some A ↔ HasType Γ t A := by
  exact ⟨infer_sound, infer_complete⟩

theorem infer_eq_none_iff (Γ : Ctx) (t : Raw) :
    infer Γ t = none ↔ ¬ Typable Γ t := by
  constructor
  · intro h ⟨A, hA⟩
    have hs := infer_complete hA
    rw [h] at hs
    cases hs
  · intro h
    cases hs : infer Γ t with
    | none => rfl
    | some A => exact False.elim (h ⟨A, infer_sound hs⟩)

theorem infer_unique_result {Γ : Ctx} {t : Raw} {A B : Ty}
    (hA : infer Γ t = some A) (hB : infer Γ t = some B) : A = B := by
  exact Option.some.inj (hA.symm.trans hB)

/-- Check the proposed type by comparing it with the one synthesized result. -/
def check (Γ : Ctx) (t : Raw) (A : Ty) : Bool := decide (infer Γ t = some A)

theorem check_eq_true_iff (Γ : Ctx) (t : Raw) (A : Ty) :
    check Γ t A = true ↔ HasType Γ t A := by
  simp [check, infer_eq_some_iff]

theorem check_eq_false_iff (Γ : Ctx) (t : Raw) (A : Ty) :
    check Γ t A = false ↔ ¬ HasType Γ t A := by
  simp [check, infer_eq_some_iff]

/-- The decision inspects only the equality of the computed and supplied types. -/
def typingDecision (Γ : Ctx) (t : Raw) (A : Ty) : Decidable (HasType Γ t A) :=
  decidable_of_iff (infer Γ t = some A) (infer_eq_some_iff Γ t A)

/-- Success carries an actual type witness; failure rules out every witness. -/
def typabilityDecision (Γ : Ctx) (t : Raw) : Decidable (Typable Γ t) :=
  match h : infer Γ t with
  | none => isFalse ((infer_eq_none_iff Γ t).mp h)
  | some A => isTrue ⟨A, infer_sound h⟩

theorem infer_scoped {Γ : Ctx} {t : Raw} {A : Ty}
    (h : infer Γ t = some A) : Scoped Γ.length t := by
  exact (infer_sound h).toScoped

theorem infer_closed {t : Raw} {A : Ty}
    (h : infer [] t = some A) : Closed t := by
  exact (infer_sound h).closed

theorem infer_out_of_range (Γ : Ctx) (i : Nat) (h : Γ.length ≤ i) :
    infer Γ (.var i) = none := by
  exact List.getElem?_eq_none h

end Lemmatheca.TypeTheory.STLC
