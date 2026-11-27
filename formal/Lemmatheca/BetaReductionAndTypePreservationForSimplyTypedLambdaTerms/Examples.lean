import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Reduction
import Lemmatheca.SimultaneousSubstitutionForSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms
open Lemmatheca.TypeTheory.STLC

def innerRedex (A : Ty) : Raw := .lam A (.app (identityTerm A) (.var 0))

def branchSource (A : Ty) : Raw := .app (identityTerm (.arrow A A)) (innerRedex A)

def rightBranch (A : Ty) : Raw := .app (identityTerm (.arrow A A)) (identityTerm A)

def discardedDiagonal (A B C : Ty) : Raw :=
  .app (.lam A (identityTerm B)) (diagonalTerm C)

def openErasure (A B : Ty) : Raw := .app (.lam A (identityTerm B)) (.var 0)

theorem open_identity (A B : Ty) :
    HasType [A, .arrow A B]
      (.app (identityTerm B) (.app (.var 1) (.var 0))) B ∧
    Beta (.app (identityTerm B) (.app (.var 1) (.var 0)))
      (.app (.var 1) (.var 0)) := by
  refine ⟨HasType.app (identity_typed _ B)
    (Lemmatheca.Entry.SimultaneousSubstitutionForSimplyTypedLambdaTerms.compound_image_typed A B), ?_⟩
  exact Beta.identity B _

theorem diamond_typing (A : Ty) :
    HasType [] (innerRedex A) (.arrow A A) ∧
    HasType [] (branchSource A) (.arrow A A) ∧
    HasType [] (rightBranch A) (.arrow A A) := by
  have hL : HasType [] (innerRedex A) (.arrow A A) :=
    HasType.lam (HasType.app (identity_typed [A] A) (HasType.var rfl))
  exact ⟨hL, HasType.app (identity_typed [] (.arrow A A)) hL,
    HasType.app (identity_typed [] (.arrow A A)) (identity_typed [] A)⟩

theorem diamond_steps (A : Ty) :
    Beta (branchSource A) (innerRedex A) ∧
    Beta (branchSource A) (rightBranch A) ∧
    Beta (innerRedex A) (identityTerm A) ∧
    Beta (rightBranch A) (identityTerm A) ∧
    innerRedex A ≠ rightBranch A := by
  have hLI : Beta (innerRedex A) (identityTerm A) :=
    Beta.lam A (Beta.identity A (.var 0))
  refine ⟨Beta.identity (.arrow A A) _, Beta.appRight _ hLI,
    hLI, Beta.identity (.arrow A A) _, ?_⟩
  simp [innerRedex, rightBranch]

theorem erasure_step (A B C : Ty) :
    Beta (discardedDiagonal A B C) (identityTerm B) := by
  exact Beta.beta A (identityTerm B) (diagonalTerm C)

theorem erasure_untypable (Γ : Ctx) (A B C T : Ty) :
    ¬ HasType Γ (discardedDiagonal A B C) T := by
  intro h
  cases h with
  | app hf hu => exact diagonal_untypable Γ C _ hu

theorem erasure_closed (A B C : Ty) : Closed (discardedDiagonal A B C) := by
  simp [discardedDiagonal, identityTerm, diagonalTerm, Closed, Scoped]

theorem neutral_example (A B : Ty) :
    HasType [.arrow A B, A] (.app (.var 0) (.var 1)) B ∧
    BetaNormal (.app (.var 0) (.var 1)) ∧
    ¬ Closed (.app (.var 0) (.var 1)) := by
  refine ⟨HasType.app (HasType.var rfl) (HasType.var rfl), ?_, ?_⟩
  · apply (BetaNormal.app_iff _ _).2
    refine ⟨BetaNormal.var 0, BetaNormal.var 1, ?_⟩
    intro D body h
    cases h
  · simp [Closed, Scoped]

theorem open_erasure (A B : Ty) :
    Beta (openErasure A B) (identityTerm B) ∧
    ¬ Closed (openErasure A B) ∧
    BetaConv (identityTerm B) (openErasure A B) := by
  have h : Beta (openErasure A B) (identityTerm B) :=
    Beta.beta A (identityTerm B) (.var 0)
  refine ⟨h, ?_, Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)⟩
  simp [openErasure, Closed, Scoped]

theorem open_constant (A B : Ty) :
    Beta (.app (constantTerm A B) (.var 0)) (.lam B (.var 1)) ∧
    HasType [A] (.app (constantTerm A B) (.var 0)) (.arrow B A) ∧
    HasType [A] (.lam B (.var 1)) (.arrow B A) := by
  exact ⟨Beta.constant A B (.var 0),
    HasType.app (constant_typed [A] A B) (HasType.var rfl),
    (Lemmatheca.Entry.SimultaneousSubstitutionForSimplyTypedLambdaTerms.opening_types A B).2.2⟩

end Lemmatheca.Entry.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms
