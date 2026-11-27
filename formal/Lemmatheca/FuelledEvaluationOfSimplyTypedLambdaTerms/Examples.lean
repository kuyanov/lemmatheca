import Lemmatheca.FuelledEvaluationOfSimplyTypedLambdaTerms.Evaluator
import Lemmatheca.TerminationOfCallByValueSimplyTypedLambdaEvaluation.Examples
import Lemmatheca.CanonicalFormsAndProgressForSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.FuelledEvaluationOfSimplyTypedLambdaTerms

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.CBV
open Lemmatheca.Entry.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms
open Lemmatheca.Entry.CanonicalFormsAndProgressForSimplyTypedLambdaTerms
open Lemmatheca.Entry.TerminationOfCallByValueSimplyTypedLambdaEvaluation

theorem zero_fuel_examples (A : Ty) :
    evalFuel 0 (identityTerm A) = .done (identityTerm A) ∧
    evalFuel 0 (.var 0) = .stuck (.var 0) ∧
    evalFuel 0 (.app (identityTerm A) (identityTerm A)) =
      .out (.app (identityTerm A) (identityTerm A)) := by
  exact ⟨rfl, rfl, rfl⟩

theorem identity_self_application_untypable (A : Ty) (Γ : Ctx) (C : Ty) :
    ¬ HasType Γ (.app (identityTerm A) (identityTerm A)) C := by
  intro ht
  obtain ⟨D, hf, ha⟩ := (HasType.app_iff Γ _ _ C).mp ht
  have heq := HasType.unique hf (identity_typed Γ A)
  have hDA : D = A := Ty.arrow.inj heq |>.1
  subst D
  exact Ty.arrow_ne_left A A ((HasType.unique (identity_typed Γ A) ha))

theorem waiting_next (A : Ty) :
    nextStep (waitingSource A) = some (rightBranch A) ∧
    nextStep (rightBranch A) = some (identityTerm A) := by
  exact ⟨rfl, rfl⟩

theorem waiting_fuel (A : Ty) :
    evalFuel 0 (waitingSource A) = .out (waitingSource A) ∧
    evalFuel 1 (waitingSource A) = .out (rightBranch A) ∧
    evalFuel 2 (waitingSource A) = .done (identityTerm A) := by
  exact ⟨rfl, rfl, rfl⟩

theorem weak_value_returned (A : Ty) (n : Nat) :
    evalFuel n (innerRedex A) = .done (innerRedex A) := by
  cases n <;> rfl

theorem omega_exhausted (A : Ty) (n : Nat) :
    evalFuel n (omega A) = .out (omega A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change evalFuel n (omega A) = .out (omega A)
    exact ih

theorem diagonal_returned (A : Ty) (n : Nat) :
    evalFuel n (diagonalTerm A) = .done (diagonalTerm A) := by
  cases n <;> rfl

end Lemmatheca.Entry.FuelledEvaluationOfSimplyTypedLambdaTerms
