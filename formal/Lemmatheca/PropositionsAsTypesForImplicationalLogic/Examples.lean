import Lemmatheca.PropositionsAsTypesForImplicationalLogic.Correspondence
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples
import Lemmatheca.SimultaneousSubstitutionForSimplyTypedLambdaTerms.Examples

namespace Lemmatheca.Entry.PropositionsAsTypesForImplicationalLogic
open Lemmatheca.TypeTheory.STLC
open Lemmatheca.TypeTheory.STLC.Implicational

def identityProof (Γ : Ctx) (A : Ty) : Deduction Γ (.arrow A A) := by
  exact .intro (.hyp 0 rfl)

def constantProof (Γ : Ctx) (A B : Ty) : Deduction Γ (.arrow A (.arrow B A)) := by
  exact .intro (.intro (.hyp 1 rfl))

def compositionProof (Γ : Ctx) (A B C : Ty) :
    Deduction Γ (.arrow (.arrow B C) (.arrow (.arrow A B) (.arrow A C))) := by
  exact .intro (.intro (.intro
    (.elim (A := B) (.hyp 2 rfl) (.elim (A := A) (.hyp 1 rfl) (.hyp 0 rfl)))))

theorem identity_readback (Γ : Ctx) (A : Ty) :
    identityProof Γ A = (show Deduction Γ (.arrow A A) from .intro (.hyp 0 rfl)) ∧
      readback (identityProof Γ A) = identityTerm A := by
  exact ⟨rfl, rfl⟩

theorem constant_readback (Γ : Ctx) (A B : Ty) :
    constantProof Γ A B = (show Deduction Γ (.arrow A (.arrow B A)) from
      .intro (.intro (.hyp 1 rfl))) ∧
      readback (constantProof Γ A B) = constantTerm A B := by
  exact ⟨rfl, rfl⟩

theorem composition_readback (Γ : Ctx) (A B C : Ty) :
    compositionProof Γ A B C =
        (show Deduction Γ (.arrow (.arrow B C) (.arrow (.arrow A B) (.arrow A C))) from
          .intro (.intro (.intro
            (.elim (A := B) (.hyp 2 rfl) (.elim (A := A) (.hyp 1 rfl) (.hyp 0 rfl)))))) ∧
      readback (compositionProof Γ A B C) = compositionTerm A B C := by
  exact ⟨rfl, rfl⟩

theorem repeated_assumptions (A : Ty) :
    let h₀ : Deduction [A, A] A := .hyp 0 rfl
    let h₁ : Deduction [A, A] A := .hyp 1 rfl
    readback h₀ = .var 0 ∧ readback h₁ = .var 1 ∧
      readback h₀ ≠ readback h₁ ∧ h₀ ≠ h₁ := by
  dsimp [readback]
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    have hv := congrArg readback h
    cases hv

def compoundArgument (A B : Ty) : Deduction [A, .arrow A B] B := by
  exact .elim (A := A) (.hyp 1 rfl) (.hyp 0 rfl)

def compoundBody (A B C : Ty) :
    Deduction [B, A, .arrow A B] (.arrow (.arrow B C) C) := by
  exact .intro (.elim (A := B) (.hyp 0 rfl) (.hyp 1 rfl))

def compoundResult (A B C : Ty) :
    Deduction [A, .arrow A B] (.arrow (.arrow B C) C) := by
  exact .intro (.elim (A := B) (.hyp 0 rfl)
    (.elim (A := A) (.hyp 2 rfl) (.hyp 1 rfl)))

theorem compound_readbacks (A B C : Ty) :
    compoundArgument A B = (show Deduction [A, .arrow A B] B from
      .elim (A := A) (.hyp 1 rfl) (.hyp 0 rfl)) ∧
    compoundBody A B C = (show Deduction [B, A, .arrow A B] (.arrow (.arrow B C) C) from
      .intro (.elim (A := B) (.hyp 0 rfl) (.hyp 1 rfl))) ∧
    compoundResult A B C = (show Deduction [A, .arrow A B] (.arrow (.arrow B C) C) from
      .intro (.elim (A := B) (.hyp 0 rfl)
        (.elim (A := A) (.hyp 2 rfl) (.hyp 1 rfl)))) ∧
    readback (compoundArgument A B) = .app (.var 1) (.var 0) ∧
    readback (compoundBody A B C) = .lam (.arrow B C) (.app (.var 0) (.var 1)) ∧
    readback (compoundResult A B C) =
      .lam (.arrow B C) (.app (.var 0) (.app (.var 2) (.var 1))) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem compound_detour (A B C : Ty) :
    readback (compoundResult A B C) =
        subst0 (readback (compoundBody A B C)) (readback (compoundArgument A B)) ∧
      Beta (readback (Deduction.elim (Deduction.intro (compoundBody A B C))
          (compoundArgument A B))) (readback (compoundResult A B C)) := by
  have h : readback (compoundResult A B C) =
      subst0 (readback (compoundBody A B C)) (readback (compoundArgument A B)) :=
    (Lemmatheca.Entry.SimultaneousSubstitutionForSimplyTypedLambdaTerms.compound_substitution B C).symm
  refine ⟨h, ?_⟩
  rw [h]
  exact Beta.beta B _ _

theorem no_diagonal_readback (A T : Ty) :
    ¬ ∃ d : Deduction [] T, readback d = diagonalTerm A := by
  rintro ⟨d, hd⟩
  have ht := readback_typing d
  rw [hd] at ht
  exact diagonal_untypable [] A T ht

end Lemmatheca.Entry.PropositionsAsTypesForImplicationalLogic
