import Lemmatheca.CanonicalFormsAndProgressForSimplyTypedLambdaTerms.Evaluation
import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.CanonicalFormsAndProgressForSimplyTypedLambdaTerms
open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.CBV
open Lemmatheca.Entry.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms

def waitingSource (A : Ty) : Raw :=
  .app (identityTerm (.arrow A A)) (rightBranch A)

theorem waiting_typed (A : Ty) :
    HasType [] (waitingSource A) (.arrow A A) := by
  exact HasType.app (identity_typed [] (.arrow A A)) (diamond_typing A).2.2

theorem waiting_steps (A : Ty) :
    Step (waitingSource A) (rightBranch A) ∧
    Step (rightBranch A) (identityTerm A) ∧ ¬ Value (rightBranch A) := by
  have hRI : Step (rightBranch A) (identityTerm A) :=
    Step.beta (.arrow A A) (.var 0) (identityTerm A) (.lam A (.var 0))
  refine ⟨Step.appRight _ (.lam (.arrow A A) (.var 0)) hRI, hRI, ?_⟩
  intro hv
  cases hv

theorem weak_value_full_redex (A : Ty) :
    Value (innerRedex A) ∧ Normal (innerRedex A) ∧
    Beta (innerRedex A) (identityTerm A) ∧ ¬ BetaNormal (innerRedex A) := by
  have hv : Value (innerRedex A) := .lam A _
  have hLI := (diamond_steps A).2.2.1
  exact ⟨hv, hv.no_step, hLI, fun hn => hn _ hLI⟩

theorem selected_branch (A : Ty) :
    Step (branchSource A) (innerRedex A) ∧ ¬ Step (branchSource A) (rightBranch A) := by
  have hSL : Step (branchSource A) (innerRedex A) :=
    Step.beta (.arrow A A) (.var 0) (innerRedex A) (.lam A _)
  exact ⟨hSL, fun hSR => (diamond_steps A).2.2.2.2 (hSL.deterministic hSR)⟩

theorem open_variable (A : Ty) :
    HasType [A] (.var 0) A ∧ Stuck (.var 0) ∧ ¬ Closed (.var 0) := by
  refine ⟨HasType.var rfl, ⟨?_, ?_⟩, ?_⟩
  · intro u h
    cases h
  · intro hv
    cases hv
  · simp [Closed, Scoped]

end Lemmatheca.Entry.CanonicalFormsAndProgressForSimplyTypedLambdaTerms
