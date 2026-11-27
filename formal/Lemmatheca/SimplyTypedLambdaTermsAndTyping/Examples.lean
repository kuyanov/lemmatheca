import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Basic

namespace Lemmatheca.TypeTheory.STLC

/-- Identity with its specified input annotation. -/
def identityTerm (A : Ty) : Raw := .lam A (.var 0)

/-- Retains the outer of two inputs. -/
def constantTerm (A B : Ty) : Raw := .lam A (.lam B (.var 1))

/-- First takes the outer function, then the inner function, then its input. -/
def compositionTerm (A B C : Ty) : Raw :=
  .lam (.arrow B C) (.lam (.arrow A B) (.lam A (.app (.var 2) (.app (.var 1) (.var 0)))))

theorem identity_typed (Γ : Ctx) (A : Ty) :
    HasType Γ (identityTerm A) (.arrow A A) := by
  exact HasType.lam (HasType.var rfl)

theorem constant_typed (Γ : Ctx) (A B : Ty) :
    HasType Γ (constantTerm A B) (.arrow A (.arrow B A)) := by
  exact HasType.lam (HasType.lam (HasType.var rfl))

theorem composition_typed (Γ : Ctx) (A B C : Ty) :
    HasType Γ (compositionTerm A B C)
      (.arrow (.arrow B C) (.arrow (.arrow A B) (.arrow A C))) := by
  exact HasType.lam (HasType.lam (HasType.lam
    (HasType.app (HasType.var rfl) (HasType.app (HasType.var rfl) (HasType.var rfl)))))

theorem variable_context_example :
    HasType [.atom 0] (.var 0) (.atom 0) ∧
      HasType [.atom 1] (.var 0) (.atom 1) := by
  exact ⟨HasType.var rfl, HasType.var rfl⟩

theorem identity_closed (A : Ty) : Closed (identityTerm A) := by
  exact HasType.closed (identity_typed [] A)

theorem constant_closed (A B : Ty) : Closed (constantTerm A B) := by
  exact HasType.closed (constant_typed [] A B)

theorem outer_variable_not_closed (A : Ty) : ¬ Closed (.lam A (.var 1)) := by
  simp [Closed, Scoped]

theorem self_application_untypable (Γ : Ctx) (n : Nat) (B : Ty) :
    ¬ HasType Γ (.app (.var n) (.var n)) B := by
  intro h
  obtain ⟨D, hf, hu⟩ := (HasType.app_iff Γ (.var n) (.var n) B).mp h
  exact Ty.arrow_ne_left D B (HasType.unique hf hu)

def diagonalTerm (A : Ty) : Raw := .lam A (.app (.var 0) (.var 0))

theorem diagonal_closed (A : Ty) : Closed (diagonalTerm A) := by
  simp [Closed, diagonalTerm, Scoped]

theorem diagonal_untypable (Γ : Ctx) (A C : Ty) :
    ¬ HasType Γ (diagonalTerm A) C := by
  intro h
  cases h with
  | lam h => exact self_application_untypable (A :: Γ) 0 _ h

/-- Selects the nearest binder, as in the displayed repeated-name example. -/
def innerProjectionTerm (A B : Ty) : Raw := .lam A (.lam B (.var 0))

theorem inner_projection_typed (Γ : Ctx) (A B : Ty) :
    HasType Γ (innerProjectionTerm A B) (.arrow A (.arrow B B)) := by
  exact HasType.lam (HasType.lam (HasType.var rfl))

theorem projections_distinct (A B : Ty) :
    innerProjectionTerm A B ≠ constantTerm A B := by
  simp [innerProjectionTerm, constantTerm]

def applicationContext : Ctx := [.atom 0, .arrow (.atom 0) (.atom 1)]

theorem application_forward_typed :
    HasType applicationContext (.app (.var 1) (.var 0)) (.atom 1) := by
  exact HasType.app (HasType.var rfl) (HasType.var rfl)

theorem application_reverse_untypable (C : Ty) :
    ¬ HasType applicationContext (.app (.var 0) (.var 1)) C := by
  intro h
  obtain ⟨D, hf, _⟩ := (HasType.app_iff applicationContext (.var 0) (.var 1) C).mp h
  have h0 : HasType applicationContext (.var 0) (.atom 0) := HasType.var rfl
  have heq := HasType.unique h0 hf
  cases heq

theorem application_both_scoped :
    Scoped 2 (.app (.var 1) (.var 0)) ∧ Scoped 2 (.app (.var 0) (.var 1)) := by
  simp [Scoped]

end Lemmatheca.TypeTheory.STLC
