import Lemmatheca.TerminationOfCallByValueSimplyTypedLambdaEvaluation.Termination
import Lemmatheca.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.TerminationOfCallByValueSimplyTypedLambdaEvaluation

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.CBV

def unusedTail : Sub := fun _ => .var 0

theorem unused_tail_example :
    Closing [] unusedTail ∧ ¬ Closed (unusedTail 0) ∧
    liftSub unusedTail 1 = .var 1 ∧ unusedTail 1 = .var 0 ∧
    liftSub unusedTail 1 ≠ unusedTail 1 := by
  refine ⟨Closing.empty unusedTail, ?_, rfl, rfl, ?_⟩
  · simp [unusedTail, Closed, Scoped]
  · simp [unusedTail, liftSub, weaken, rename]

def openApplication (A : Ty) : Raw := .app (.var 0) (identityTerm A)

theorem open_application_typing (A : Ty) :
    HasType [.arrow (.arrow A A) (.arrow A A)] (openApplication A) (.arrow A A) := by
  exact HasType.app (HasType.var rfl) (identity_typed _ A)

theorem identity_closing (A : Ty) :
    Closing [.arrow (.arrow A A) (.arrow A A)]
      (headSub (identityTerm (.arrow A A)) idSub) := by
  exact Closing.extend (Closing.empty idSub) (Value.lam (.arrow A A) (.var 0))
    (Lemmatheca.Entry.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms.identity_reducible
      (.arrow A A))

theorem open_instance_calculation (A : Ty) :
    subst (headSub (identityTerm (.arrow A A)) idSub) (openApplication A) =
      .app (identityTerm (.arrow A A)) (identityTerm A) := by
  rfl

theorem open_instance_step (A : Ty) :
    Step (subst (headSub (identityTerm (.arrow A A)) idSub) (openApplication A))
      (identityTerm A) := by
  rw [open_instance_calculation]
  exact Step.beta (.arrow A A) (.var 0) (identityTerm A) (Value.lam A (.var 0))

def omega (A : Ty) : Raw := .app (diagonalTerm A) (diagonalTerm A)

theorem omega_closed (A : Ty) : Closed (omega A) := by
  exact ⟨diagonal_closed A, diagonal_closed A⟩

theorem omega_step (A : Ty) : Step (omega A) (omega A) := by
  exact Step.beta A (.app (.var 0) (.var 0)) (diagonalTerm A)
    (Value.lam A (.app (.var 0) (.var 0)))

theorem omega_reduct_eq (A : Ty) {t : Raw} (h : Steps (omega A) t) : t = omega A := by
  induction h with
  | refl => rfl
  | tail h step ih =>
    rw [ih] at step
    exact step.deterministic (omega_step A)

theorem omega_not_halts (A : Ty) : ¬ Halts (omega A) := by
  rintro ⟨v, hv, hvalue⟩
  rw [omega_reduct_eq A hv] at hvalue
  cases hvalue

theorem omega_untypable (A : Ty) (Γ : Ctx) (C : Ty) : ¬ HasType Γ (omega A) C := by
  intro ht
  obtain ⟨D, _, hu⟩ := (HasType.app_iff Γ (diagonalTerm A) (diagonalTerm A) C).mp ht
  exact diagonal_untypable Γ A D hu

end Lemmatheca.Entry.TerminationOfCallByValueSimplyTypedLambdaEvaluation
