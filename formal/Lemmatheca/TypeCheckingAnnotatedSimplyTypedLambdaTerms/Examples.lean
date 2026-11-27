import Lemmatheca.TypeCheckingAnnotatedSimplyTypedLambdaTerms.Basic
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.TypeTheory.STLC

theorem infer_identity (Γ : Ctx) (A : Ty) :
    infer Γ (identityTerm A) = some (.arrow A A) := by
  exact infer_complete (identity_typed Γ A)

theorem infer_constant (Γ : Ctx) (A B : Ty) :
    infer Γ (constantTerm A B) = some (.arrow A (.arrow B A)) := by
  exact infer_complete (constant_typed Γ A B)

theorem infer_composition (Γ : Ctx) (A B C : Ty) :
    infer Γ (compositionTerm A B C) =
      some (.arrow (.arrow B C) (.arrow (.arrow A B) (.arrow A C))) := by
  exact infer_complete (composition_typed Γ A B C)

theorem infer_forward_application :
    infer applicationContext (.app (.var 1) (.var 0)) = some (.atom 1) := by
  rfl

theorem infer_reverse_application :
    infer applicationContext (.app (.var 0) (.var 1)) = none := by
  rfl

theorem infer_identity_self_application :
    infer [] (.app (identityTerm (.atom 0)) (identityTerm (.atom 0))) = none := by
  rfl

theorem infer_self_application (Γ : Ctx) (i : Nat) :
    infer Γ (.app (.var i) (.var i)) = none := by
  apply (infer_eq_none_iff Γ _).mpr
  rintro ⟨B, h⟩
  exact self_application_untypable Γ i B h

theorem infer_diagonal (Γ : Ctx) (A : Ty) :
    infer Γ (diagonalTerm A) = none := by
  apply (infer_eq_none_iff Γ _).mpr
  rintro ⟨B, h⟩
  exact diagonal_untypable Γ A B h

theorem infer_outer_variable (A B : Ty) :
    infer [B] (.lam A (.var 1)) = some (.arrow A B) := by
  rfl

theorem infer_outer_variable_empty (A : Ty) :
    infer [] (.lam A (.var 1)) = none := by
  rfl

theorem check_identity_annotations (Γ : Ctx) :
    check Γ (identityTerm (.atom 0)) (.arrow (.atom 0) (.atom 0)) = true ∧
      check Γ (identityTerm (.atom 0)) (.arrow (.atom 1) (.atom 1)) = false := by
  simp [check, infer_identity]

theorem identity_annotations_distinct : identityTerm (.atom 0) ≠ identityTerm (.atom 1) := by
  simp [identityTerm]

end Lemmatheca.TypeTheory.STLC
