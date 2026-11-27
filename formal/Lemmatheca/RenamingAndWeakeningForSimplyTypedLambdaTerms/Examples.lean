import Lemmatheca.RenamingAndWeakeningForSimplyTypedLambdaTerms.Renaming
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.Entry.RenamingAndWeakeningForSimplyTypedLambdaTerms
open Lemmatheca.TypeTheory.STLC

theorem moving_outer_typing (A B C : Ty) :
    HasType [B] (.lam A (.var 1)) (.arrow A B) ∧
      HasType [C, B] (.lam A (.var 2)) (.arrow A B) := by
  exact ⟨HasType.lam (HasType.var rfl), HasType.lam (HasType.var rfl)⟩

theorem lifted_shift_values :
    liftRen Nat.succ 0 = 0 ∧ liftRen Nat.succ 1 = 2 ∧ Nat.succ 0 = 1 := by
  exact ⟨rfl, rfl, rfl⟩

theorem weaken_outer (A : Ty) :
    weaken (.lam A (.var 1)) = .lam A (.var 2) := by
  rfl

theorem capture_source_typed (A B : Ty) :
    HasType [.arrow A B] (.lam A (.app (.var 1) (.var 0))) (.arrow A B) := by
  exact HasType.lam (HasType.app (HasType.var rfl) (HasType.var rfl))

theorem capture_weakening (A : Ty) :
    weaken (.lam A (.app (.var 1) (.var 0))) = .lam A (.app (.var 2) (.var 0)) := by
  rfl

theorem capture_target_typed (A B C : Ty) :
    HasType [C, .arrow A B] (.lam A (.app (.var 2) (.var 0))) (.arrow A B) := by
  exact weaken_typing (capture_source_typed A B) C

theorem naive_shift_typed_iff (A B C : Ty) :
    HasType [C, .arrow A B] (.lam A (.app (.var 2) (.var 1))) (.arrow A B) ↔ C = A := by
  constructor
  · intro h
    cases h with
    | lam hb =>
      cases hb with
      | app hf hu =>
        have hfun := HasType.unique hf (HasType.var (show Lookup [A, C, .arrow A B] 2 (.arrow A B) from rfl))
        have harg := HasType.unique hu (HasType.var (show Lookup [A, C, .arrow A B] 1 C from rfl))
        exact harg.symm.trans (Ty.arrow.inj hfun).1
  · intro h
    subst C
    exact HasType.lam (HasType.app (HasType.var rfl) (HasType.var rfl))

theorem capture_terms_distinct (A : Ty) :
    .lam A (.app (.var 2) (.var 1)) ≠ weaken (.lam A (.app (.var 1) (.var 0))) ∧
      .lam A (.app (.var 0) (.var 0)) ≠ weaken (.lam A (.app (.var 1) (.var 0))) ∧
      (Raw.lam A (.app (.var 2) (.var 1))) ≠ .lam A (.app (.var 0) (.var 0)) := by
  simp [weaken, rename, liftRen]

theorem noninjective_respecting_example (A : Ty) :
    RenRespects [A, A] [A] (fun _ => 0) ∧
      ¬ Function.Injective (fun _ : Nat => (0 : Nat)) ∧
      HasType [A, A] (.var 1) A ∧
      rename (fun _ => 0) (.var 1) = .var 0 ∧
      HasType [A] (rename (fun _ => 0) (.var 1)) A := by
  refine ⟨?_, ?_, HasType.var rfl, rfl, HasType.var rfl⟩
  · intro i B h
    cases i with
    | zero => exact h
    | succ i =>
      cases i with
      | zero => exact h
      | succ i => simp [Lookup] at h
  · intro h
    have h01 : (0 : Nat) = 1 := h rfl
    omega

theorem arbitrary_map_counterexample :
    ¬ RenRespects [.atom 0, .atom 1] [.atom 0, .atom 1] (fun _ => 0) ∧
      HasType [.atom 0, .atom 1] (.var 1) (.atom 1) ∧
      rename (fun _ => 0) (.var 1) = .var 0 ∧
      ¬ HasType [.atom 0, .atom 1] (rename (fun _ => 0) (.var 1)) (.atom 1) := by
  have hnot : ¬ HasType [.atom 0, .atom 1] (.var 0) (.atom 1) := by
    intro h
    have heq := HasType.unique (HasType.var (show Lookup [.atom 0, .atom 1] 0 (.atom 0) from rfl)) h
    cases heq
  refine ⟨?_, HasType.var rfl, rfl, hnot⟩
  intro h
  exact hnot (HasType.var (h (show Lookup [.atom 0, .atom 1] 1 (.atom 1) from rfl)))

theorem double_lift_values (ρ : Ren) (i : Nat) :
    liftRen (liftRen ρ) 0 = 0 ∧ liftRen (liftRen ρ) 1 = 1 ∧
      liftRen (liftRen ρ) (i + 2) = ρ i + 2 := by
  exact ⟨rfl, rfl, rfl⟩

theorem two_binder_renaming (A B : Ty) (ρ : Ren) :
    rename ρ (.lam A (.lam B (.app (.app (.var 2) (.var 1)) (.var 0)))) =
      .lam A (.lam B (.app (.app (.var (ρ 0 + 2)) (.var 1)) (.var 0))) := by
  rfl

theorem two_binder_four (A B : Ty) (ρ : Ren) (hρ : ρ 0 = 4) :
    rename ρ (.lam A (.lam B (.app (.app (.var 2) (.var 1)) (.var 0)))) =
      .lam A (.lam B (.app (.app (.var 6) (.var 1)) (.var 0))) := by
  rw [two_binder_renaming, hρ]

end Lemmatheca.Entry.RenamingAndWeakeningForSimplyTypedLambdaTerms
