import Lemmatheca.SimultaneousSubstitutionForSimplyTypedLambdaTerms.Substitution
import Mathlib.Logic.Relation

/-! Full compatible beta reduction on the shared raw pure-arrow STLC. -/
namespace Lemmatheca.TypeTheory.STLC

inductive Beta : Raw → Raw → Prop where
  | beta (A : Ty) (body arg : Raw) :
      Beta (.app (.lam A body) arg) (subst0 body arg)
  | lam (A : Ty) {body body' : Raw} :
      Beta body body' → Beta (.lam A body) (.lam A body')
  | appLeft (arg : Raw) {f f' : Raw} :
      Beta f f' → Beta (.app f arg) (.app f' arg)
  | appRight (f : Raw) {arg arg' : Raw} :
      Beta arg arg' → Beta (.app f arg) (.app f arg')

abbrev BetaSteps : Raw → Raw → Prop := Relation.ReflTransGen Beta

abbrev BetaConv : Raw → Raw → Prop := Relation.EqvGen Beta

def BetaNormal (t : Raw) : Prop := ∀ u, ¬ Beta t u

namespace Beta

theorem identity (A : Ty) (u : Raw) :
    Beta (.app (.lam A (.var 0)) u) u := by
  exact Beta.beta A (.var 0) u

theorem constant (A B : Ty) (u : Raw) :
    Beta (.app (.lam A (.lam B (.var 1))) u) (.lam B (weaken u)) := by
  exact Beta.beta A (.lam B (.var 1)) u

theorem preserve_scoped {s t : Raw} (h : Beta s t) {n : Nat}
    (hs : Scoped n s) : Scoped n t := by
  induction h generalizing n with
  | beta A body arg => exact subst0_scoped hs.1 hs.2
  | lam A h ih => exact ih hs
  | appLeft arg h ih => exact ⟨ih hs.1, hs.2⟩
  | appRight f h ih => exact ⟨hs.1, ih hs.2⟩

theorem preserve_type {s t : Raw} (h : Beta s t) {Γ : Ctx} {T : Ty}
    (hs : HasType Γ s T) : HasType Γ t T := by
  induction h generalizing Γ T with
  | beta A body arg =>
    cases hs with
    | app hf hu =>
      cases hf with
      | lam hb => exact subst0_typing hb hu
  | lam A h ih =>
    cases hs with
    | lam hb => exact HasType.lam (ih hb)
  | appLeft arg h ih =>
    cases hs with
    | app hf hu => exact HasType.app (ih hf) hu
  | appRight f h ih =>
    cases hs with
    | app hf hu => exact HasType.app hf (ih hu)

end Beta

namespace BetaSteps

theorem preserve_scoped {s t : Raw} (h : BetaSteps s t) {n : Nat}
    (hs : Scoped n s) : Scoped n t := by
  induction h with
  | refl => exact hs
  | tail hstep step ih => exact step.preserve_scoped ih

theorem preserve_type {s t : Raw} (h : BetaSteps s t) {Γ : Ctx} {T : Ty}
    (hs : HasType Γ s T) : HasType Γ t T := by
  induction h with
  | refl => exact hs
  | tail hstep step ih => exact step.preserve_type ih

end BetaSteps

namespace BetaNormal

theorem var (i : Nat) : BetaNormal (.var i) := by
  intro u h
  cases h

theorem lam_iff (A : Ty) (body : Raw) :
    BetaNormal (.lam A body) ↔ BetaNormal body := by
  constructor
  · intro h u hu
    exact h _ (Beta.lam A hu)
  · intro h u hu
    cases hu with
    | lam A hstep => exact h _ hstep

theorem app_iff (f u : Raw) :
    BetaNormal (.app f u) ↔
      BetaNormal f ∧ BetaNormal u ∧ ∀ A body, f ≠ .lam A body := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro f' hf
      exact h _ (Beta.appLeft u hf)
    · intro u' hu
      exact h _ (Beta.appRight f hu)
    · intro A body heq
      subst f
      exact h _ (Beta.beta A body u)
  · rintro ⟨hf, hu, hn⟩ t h
    cases h with
    | beta A body arg => exact hn A body rfl
    | appLeft arg hstep => exact hf _ hstep
    | appRight f hstep => exact hu _ hstep

end BetaNormal

end Lemmatheca.TypeTheory.STLC
