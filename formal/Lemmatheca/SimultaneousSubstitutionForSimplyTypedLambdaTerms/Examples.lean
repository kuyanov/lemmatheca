import Lemmatheca.SimultaneousSubstitutionForSimplyTypedLambdaTerms.Substitution
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.Entry.SimultaneousSubstitutionForSimplyTypedLambdaTerms
open Lemmatheca.TypeTheory.STLC

theorem opening_types (A B : Ty) :
    HasType [A, A] (.lam B (.var 1)) (.arrow B A) ∧
    HasType [A] (.var 0) A ∧
    HasType [A] (.lam B (.var 1)) (.arrow B A) := by
  exact ⟨HasType.lam (HasType.var rfl), HasType.var rfl, HasType.lam (HasType.var rfl)⟩

theorem opening_calculation (B : Ty) :
    subst0 (.lam B (.var 1)) (.var 0) = .lam B (.var 1) ∧
    (Raw.lam B (.var 1)) ≠ .lam B (.var 0) := by
  constructor
  · rfl
  · simp

theorem opening_naive_type_iff (A B : Ty) :
    HasType [A] (.lam B (.var 0)) (.arrow B A) ↔ A = B := by
  constructor
  · intro h
    have h' : HasType [A] (.lam B (.var 0)) (.arrow B B) := HasType.lam (HasType.var rfl)
    exact (Ty.arrow.inj (HasType.unique h h')).2
  · intro h
    subst A
    exact HasType.lam (HasType.var rfl)

theorem capture_source_typed (A B : Ty) :
    HasType [A, A] (.lam (.arrow A B) (.app (.var 0) (.var 1)))
      (.arrow (.arrow A B) B) := by
  exact HasType.lam (HasType.app (HasType.var rfl) (HasType.var rfl))

theorem capture_substitution (A B : Ty) :
    subst0 (.lam (.arrow A B) (.app (.var 0) (.var 1))) (.var 0) =
      .lam (.arrow A B) (.app (.var 0) (.var 1)) := by
  rfl

theorem capture_result_typed (A B : Ty) :
    HasType [A] (.lam (.arrow A B) (.app (.var 0) (.var 1)))
      (.arrow (.arrow A B) B) := by
  exact HasType.lam (HasType.app (HasType.var rfl) (HasType.var rfl))

theorem capture_distinct (A B : Ty) :
    (Raw.lam (.arrow A B) (.app (.var 0) (.var 1))) ≠
      .lam (.arrow A B) (.app (.var 0) (.var 0)) := by
  simp

theorem compound_image_typed (A B : Ty) :
    HasType [A, .arrow A B] (.app (.var 1) (.var 0)) B := by
  exact HasType.app (HasType.var rfl) (HasType.var rfl)

theorem compound_source_typed (A B C : Ty) :
    HasType [B, A, .arrow A B] (.lam (.arrow B C) (.app (.var 0) (.var 1)))
      (.arrow (.arrow B C) C) := by
  exact HasType.lam (HasType.app (HasType.var rfl) (HasType.var rfl))

theorem compound_weaken :
    weaken (.app (.var 1) (.var 0)) = .app (.var 2) (.var 1) := by
  rfl

theorem compound_substitution (B C : Ty) :
    subst0 (.lam (.arrow B C) (.app (.var 0) (.var 1))) (.app (.var 1) (.var 0)) =
      .lam (.arrow B C) (.app (.var 0) (.app (.var 2) (.var 1))) := by
  rfl

theorem compound_result_typed (A B C : Ty) :
    HasType [A, .arrow A B] (.lam (.arrow B C) (.app (.var 0) (.app (.var 2) (.var 1))))
      (.arrow (.arrow B C) C) := by
  exact HasType.lam (HasType.app (HasType.var rfl) (HasType.app (HasType.var rfl) (HasType.var rfl)))

theorem compound_not_renaming_image (ρ : Ren) (i : Nat) :
    rename ρ (.var i) ≠ .app (.var 1) (.var 0) := by
  simp [rename]

theorem one_pass :
    subst (renSub Nat.succ) (.var 0) = .var 1 ∧
    subst (renSub Nat.succ) (subst (renSub Nat.succ) (.var 0)) = .var 2 ∧
    compSub (renSub Nat.succ) (renSub Nat.succ) 0 = .var 2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem composition_order :
    subst (fun _ => .var 0) (subst (renSub Nat.succ) (.var 0)) = .var 0 ∧
    subst (renSub Nat.succ) (subst (fun _ => .var 0) (.var 0)) = .var 1 ∧
    compSub (fun _ => .var 0) (renSub Nat.succ) ≠
      compSub (renSub Nat.succ) (fun _ => .var 0) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h0 : (Raw.var 0) = Raw.var 1 := congrFun h 0
  cases h0

end Lemmatheca.Entry.SimultaneousSubstitutionForSimplyTypedLambdaTerms
