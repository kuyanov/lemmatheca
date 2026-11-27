import Lemmatheca.CaptureAvoidingTypeSubstitutionInSystemF.Basic
import Lemmatheca.SystemFTypesAndTypeVariableScope.Examples

namespace Lemmatheca.Entry.CaptureAvoidingTypeSubstitutionInSystemF

open Lemmatheca.TypeTheory.SystemF

/-- The free arrow image B (also called U in the nested-opening example). -/
def openArrow : Ty := .arr (.var 0) (.var 0)

def nestedBody : Ty := .all (.all (.arr (.var 2) (.arr (.var 1) (.var 0))))

def constantArrowSub : Ty.Sub := fun _ => openArrow

/-- The explicitly faulty map delta fixes zero but omits image weakening. -/
def naiveArrowLift : Ty.Sub
  | 0 => .var 0
  | _ + 1 => openArrow

theorem constant_I_scoped (n : Nat) :
    Ty.SubScoped n 0 (fun _ => Examples.I) := by
  intro _ _
  exact Examples.I_closed

theorem openArrow_scoped : Scoped 1 openArrow := by
  simp [Scoped, openArrow]

theorem nestedBody_scoped_one : Scoped 1 nestedBody := by
  simp [Scoped, nestedBody]

theorem nestedBody_scoped_two : Scoped 2 nestedBody := by
  simp [Scoped, nestedBody]

theorem nested_opening :
    Ty.subst0 nestedBody openArrow =
      .all (.all (.arr (.arr (.var 2) (.var 2)) (.arr (.var 1) (.var 0)))) := by
  rfl

theorem nested_opening_scoped : Scoped 1 (Ty.subst0 nestedBody openArrow) := by
  rw [nested_opening]
  simp [Scoped]

theorem nested_opening_not_closed : ¬ Closed (Ty.subst0 nestedBody openArrow) := by
  rw [nested_opening]
  simp [Closed, Scoped]

theorem openArrow_weaken : Ty.weaken openArrow = .arr (.var 1) (.var 1) := by
  rfl

theorem capture_substitution :
    Ty.subst constantArrowSub Examples.O =
      .all (.arr (.var 0) (.arr (.var 1) (.var 1))) := by
  rfl

theorem capture_naive :
    Ty.all (Ty.subst naiveArrowLift (.arr (.var 0) (.var 1))) =
      .all (.arr (.var 0) (.arr (.var 0) (.var 0))) := by
  rfl

theorem capture_correct_scoped : Scoped 1 (Ty.subst constantArrowSub Examples.O) := by
  rw [capture_substitution]
  simp [Scoped]

theorem capture_correct_not_closed : ¬ Closed (Ty.subst constantArrowSub Examples.O) := by
  rw [capture_substitution]
  simp [Closed, Scoped]

theorem capture_naive_closed :
    Closed (Ty.all (Ty.subst naiveArrowLift (.arr (.var 0) (.var 1)))) := by
  rw [capture_naive]
  simp [Closed, Scoped]

theorem capture_naive_scoped :
    Scoped 1 (Ty.all (Ty.subst naiveArrowLift (.arr (.var 0) (.var 1)))) := by
  rw [capture_naive]
  simp [Scoped]

theorem capture_distinct :
    Ty.subst constantArrowSub Examples.O ≠
      Ty.all (Ty.subst naiveArrowLift (.arr (.var 0) (.var 1))) := by
  rw [capture_substitution, capture_naive]
  decide

theorem self_instantiation :
    Ty.subst0 openArrow Examples.I = .arr Examples.I Examples.I := by
  rfl

theorem self_instantiation_closed : Closed (Ty.subst0 openArrow Examples.I) := by
  rw [self_instantiation]
  exact ⟨Examples.I_closed, Examples.I_closed⟩

end Lemmatheca.Entry.CaptureAvoidingTypeSubstitutionInSystemF
