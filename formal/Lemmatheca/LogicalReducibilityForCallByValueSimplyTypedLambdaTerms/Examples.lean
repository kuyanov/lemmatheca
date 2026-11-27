import Lemmatheca.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms.Reducibility
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.Entry.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms

open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.CBV

theorem identity_reducible (A : Ty) : Reducible (.arrow A A) (identityTerm A) := by
  refine ⟨identity_typed [] A, (Value.lam A (.var 0)).halts, ?_⟩
  intro a ha
  obtain ⟨v, hav, hv, hRv⟩ := ha.returns
  have hright : Steps (.app (identityTerm A) a) (.app (identityTerm A) v) :=
    Relation.ReflTransGen.lift (p := Step) (Raw.app (identityTerm A))
      (fun _ _ h => Step.appRight (identityTerm A) (.lam A (.var 0)) h) _ _ hav
  have hbeta : Step (.app (identityTerm A) v) v :=
    Step.beta A (.var 0) v hv
  exact (reducible_steps A (hright.tail hbeta)).2
    (.app (identity_typed [] A) ha.typing) hRv

/-- An actual weak predecessor of identity with an untypable value argument. -/
def badSource (A : Ty) : Raw :=
  .app (.lam (.arrow A A) (identityTerm A)) (diagonalTerm A)

theorem source_typing_counterexample (A : Ty) :
    Step (badSource A) (identityTerm A) ∧
    Reducible (.arrow A A) (identityTerm A) ∧
    ∀ C, ¬ HasType [] (badSource A) C := by
  refine ⟨?_, identity_reducible A, ?_⟩
  · exact Step.beta (.arrow A A) (identityTerm A) (diagonalTerm A) (.lam A _)
  · intro C ht
    obtain ⟨D, _, hd⟩ := (HasType.app_iff _ _ _ _).mp ht
    exact diagonal_untypable [] A D hd

end Lemmatheca.Entry.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms
