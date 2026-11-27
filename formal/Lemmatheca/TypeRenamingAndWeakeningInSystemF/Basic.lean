import Lemmatheca.SystemFTypesAndTypeVariableScope.Basic
import Lemmatheca.RenamingAndWeakeningForSimplyTypedLambdaTerms.Renaming

/-! Type renaming uses the already shared total natural-index maps. The same
lift now protects a universal type binder, rather than a term abstraction. -/
namespace Lemmatheca.TypeTheory.STLC

theorem liftRen_succ (ρ : Ren) :
    liftRen ρ ∘ Nat.succ = Nat.succ ∘ ρ := by
  funext i
  rfl

theorem liftRen_injective {ρ : Ren} (hρ : Function.Injective ρ) :
    Function.Injective (liftRen ρ) := by
  intro i j h
  cases i with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [liftRen] at h
  | succ i =>
    cases j with
    | zero => simp [liftRen] at h
    | succ j => exact congrArg Nat.succ (hρ (Nat.succ.inj h))

end Lemmatheca.TypeTheory.STLC

namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Ty

/-- Only the available source prefix must map into the available target prefix. -/
def Bounded (n m : Nat) (ρ : Ren) : Prop := ∀ i, i < n → ρ i < m

namespace Bounded

theorem zero (m : Nat) (ρ : Ren) : Bounded 0 m ρ := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

theorem target_zero_iff (n : Nat) (ρ : Ren) :
    Bounded n 0 ρ ↔ n = 0 := by
  cases n with
  | zero => exact ⟨fun _ => rfl, fun _ => zero 0 ρ⟩
  | succ n =>
    constructor
    · intro h
      exact (Nat.not_lt_zero _ (h 0 (Nat.zero_lt_succ n))).elim
    · intro h
      cases h

theorem identity (n : Nat) : Bounded n n id := by
  intro i hi
  exact hi

theorem succ (n : Nat) : Bounded n (n + 1) Nat.succ := by
  intro i hi
  exact Nat.succ_lt_succ hi

theorem comp {n m k : Nat} {ρ σ : Ren}
    (hσ : Bounded m k σ) (hρ : Bounded n m ρ) :
    Bounded n k (σ ∘ ρ) := by
  intro i hi
  exact hσ (ρ i) (hρ i hi)

theorem lift {n m : Nat} {ρ : Ren} (hρ : Bounded n m ρ) :
    Bounded (n + 1) (m + 1) (liftRen ρ) := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ m
  | succ i => exact Nat.succ_lt_succ (hρ i (Nat.lt_of_succ_lt_succ hi))

end Bounded

def rename (ρ : Ren) : Ty → Ty
  | .var i => .var (ρ i)
  | .arr A B => .arr (rename ρ A) (rename ρ B)
  | .all A => .all (rename (liftRen ρ) A)

theorem rename_congr_scoped {n : Nat} {A : Ty} {ρ σ : Ren}
    (hA : Scoped n A) (hρσ : ∀ i, i < n → ρ i = σ i) :
    rename ρ A = rename σ A := by
  induction A generalizing n ρ σ with
  | var i => exact congrArg var (hρσ i hA)
  | arr A B ihA ihB =>
    exact congrArg₂ arr (ihA hA.1 hρσ) (ihB hA.2 hρσ)
  | all A ih =>
    apply congrArg all
    apply ih hA
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (hρσ i (Nat.lt_of_succ_lt_succ hi))

theorem rename_congr {ρ σ : Ren} (hρσ : ∀ i, ρ i = σ i) (A : Ty) :
    rename ρ A = rename σ A := by
  apply rename_congr_scoped (Scoped.at_scopeBound A)
  intro i _hi
  exact hρσ i

theorem rename_id (A : Ty) : rename id A = A := by
  induction A with
  | var i => rfl
  | arr A B ihA ihB => simp only [rename, ihA, ihB]
  | all A ih => simp only [rename, STLC.liftRen_id, ih]

theorem rename_comp (σ ρ : Ren) (A : Ty) :
    rename σ (rename ρ A) = rename (σ ∘ ρ) A := by
  induction A generalizing σ ρ with
  | var i => rfl
  | arr A B ihA ihB => simp only [rename, ihA, ihB]
  | all A ih => simp only [rename, ih, STLC.liftRen_comp]

theorem rename_closed {A : Ty} (hA : Closed A) (ρ : Ren) :
    rename ρ A = A := by
  have h : rename ρ A = rename id A :=
    rename_congr_scoped hA (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (rename_id A)

def weaken (A : Ty) : Ty := rename Nat.succ A

theorem rename_weaken (ρ : Ren) (A : Ty) :
    rename (liftRen ρ) (weaken A) = weaken (rename ρ A) := by
  change rename (liftRen ρ) (rename Nat.succ A) = rename Nat.succ (rename ρ A)
  rw [rename_comp, rename_comp, STLC.liftRen_succ]

theorem rename_injective {ρ : Ren} (hρ : Function.Injective ρ) :
    Function.Injective (rename ρ) := by
  intro A B h
  induction A generalizing ρ B with
  | var i =>
    cases B with
    | var j => exact congrArg var (hρ (var.inj h))
    | arr B C => cases h
    | all B => cases h
  | arr A C ihA ihC =>
    cases B with
    | var j => cases h
    | arr B D =>
      have hs := arr.inj h
      exact congrArg₂ arr (ihA hρ hs.1) (ihC hρ hs.2)
    | all B => cases h
  | all A ih =>
    cases B with
    | var j => cases h
    | arr B C => cases h
    | all B => exact congrArg all (ih (STLC.liftRen_injective hρ) (all.inj h))

theorem weaken_injective : Function.Injective weaken := by
  exact rename_injective Nat.succ_injective

theorem swap01_bounded {n : Nat} (hn : 2 ≤ n) :
    Bounded n n STLC.swap01 := by
  intro i hi
  cases i with
  | zero => change 1 < n; omega
  | succ i =>
    cases i with
    | zero => change 0 < n; omega
    | succ i => exact hi

theorem swap01_not_bounded_one : ¬ Bounded 1 1 STLC.swap01 := by
  intro h
  have hi := h 0 (by decide)
  exact (Nat.lt_irrefl 1) hi

theorem rename_swap01_involutive (A : Ty) :
    rename STLC.swap01 (rename STLC.swap01 A) = A := by
  have hs : STLC.swap01 ∘ STLC.swap01 = id := funext STLC.swap01_involutive
  rw [rename_comp, hs, rename_id]

end Ty

namespace Scoped

theorem rename {n m : Nat} {A : Ty} {ρ : Ren}
    (hA : Scoped n A) (hρ : Ty.Bounded n m ρ) :
    Scoped m (Ty.rename ρ A) := by
  induction A generalizing n m ρ with
  | var i => exact hρ i hA
  | arr A B ihA ihB => exact ⟨ihA hA.1 hρ, ihB hA.2 hρ⟩
  | all A ih => exact ih hA hρ.lift

theorem of_rename {n m : Nat} {A : Ty} {ρ : Ren}
    (hA : Scoped m (Ty.rename ρ A)) (hρ : ∀ i, ρ i < m → i < n) :
    Scoped n A := by
  induction A generalizing n m ρ with
  | var i => exact hρ i hA
  | arr A B ihA ihB => exact ⟨ihA hA.1 hρ, ihB hA.2 hρ⟩
  | all A ih =>
    apply ih hA
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ n
    | succ i => exact Nat.succ_lt_succ (hρ i (Nat.lt_of_succ_lt_succ hi))

end Scoped

namespace Ty

theorem scoped_weaken_iff (n : Nat) (A : Ty) :
    Scoped (n + 1) (weaken A) ↔ Scoped n A := by
  constructor
  · intro h
    apply Scoped.of_rename h
    intro i hi
    exact Nat.lt_of_succ_lt_succ hi
  · intro h
    exact h.rename (Bounded.succ n)

end Ty

end Lemmatheca.TypeTheory.SystemF
