import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Basic

/-! Total raw renaming on the shared extrinsic, newest-first STLC syntax. -/
namespace Lemmatheca.TypeTheory.STLC

abbrev Ren := Nat → Nat

def RenRespects (Γ Δ : Ctx) (ρ : Ren) : Prop :=
  ∀ {i A}, Lookup Γ i A → Lookup Δ (ρ i) A

def liftRen (ρ : Ren) : Ren
  | 0 => 0
  | i + 1 => ρ i + 1

def rename (ρ : Ren) : Raw → Raw
  | .var i => .var (ρ i)
  | .lam A t => .lam A (rename (liftRen ρ) t)
  | .app f u => .app (rename ρ f) (rename ρ u)

namespace RenRespects

theorem identity (Γ : Ctx) : RenRespects Γ Γ id := by
  intro i A h
  exact h

theorem comp {Γ Δ Θ : Ctx} {ρ σ : Ren}
    (hσ : RenRespects Δ Θ σ) (hρ : RenRespects Γ Δ ρ) :
    RenRespects Γ Θ (σ ∘ ρ) := by
  intro i A h
  exact hσ (hρ h)

theorem lift {Γ Δ : Ctx} {ρ : Ren} (hρ : RenRespects Γ Δ ρ) (A : Ty) :
    RenRespects (A :: Γ) (A :: Δ) (liftRen ρ) := by
  intro i B h
  cases i with
  | zero => exact h
  | succ i => exact hρ h

theorem bound {Γ Δ : Ctx} {ρ : Ren} (hρ : RenRespects Γ Δ ρ)
    {i : Nat} (hi : i < Γ.length) : ρ i < Δ.length := by
  have h : Lookup Γ i Γ[i] := by simp [Lookup]
  exact Lookup.bound (hρ h)

end RenRespects

theorem rename_typing {Γ Δ : Ctx} {ρ : Ren} {t : Raw} {A : Ty}
    (hρ : RenRespects Γ Δ ρ) (ht : HasType Γ t A) :
    HasType Δ (rename ρ t) A := by
  induction ht generalizing Δ ρ with
  | var h => exact HasType.var (hρ h)
  | lam h ih => exact HasType.lam (ih (hρ.lift _))
  | app hf hu ihf ihu => exact HasType.app (ihf hρ) (ihu hρ)

theorem rename_scoped {n m : Nat} {ρ : Ren} {t : Raw}
    (ht : Scoped n t) (hρ : ∀ i, i < n → ρ i < m) :
    Scoped m (rename ρ t) := by
  induction t generalizing n m ρ with
  | var i => exact hρ i ht
  | lam A t ih =>
    apply ih ht
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ m
    | succ i => exact Nat.succ_lt_succ (hρ i (Nat.lt_of_succ_lt_succ hi))
  | app f u ihf ihu => exact ⟨ihf ht.1 hρ, ihu ht.2 hρ⟩

theorem liftRen_id : liftRen id = id := by
  funext i
  cases i <;> rfl

theorem liftRen_comp (σ ρ : Ren) :
    liftRen (σ ∘ ρ) = liftRen σ ∘ liftRen ρ := by
  funext i
  cases i <;> rfl

theorem rename_id (t : Raw) : rename id t = t := by
  induction t with
  | var i => rfl
  | lam A t ih => simp only [rename, liftRen_id, ih]
  | app f u ihf ihu => simp only [rename, ihf, ihu]

theorem rename_comp (σ ρ : Ren) (t : Raw) :
    rename σ (rename ρ t) = rename (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var i => rfl
  | lam A t ih => simp only [rename, ih, liftRen_comp]
  | app f u ihf ihu => simp only [rename, ihf, ihu]

theorem rename_congr_scoped {n : Nat} {t : Raw} {ρ σ : Ren}
    (ht : Scoped n t) (hρσ : ∀ i, i < n → ρ i = σ i) :
    rename ρ t = rename σ t := by
  induction t generalizing n ρ σ with
  | var i => exact congrArg Raw.var (hρσ i ht)
  | lam A t ih =>
    apply congrArg (Raw.lam A)
    apply ih ht
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (hρσ i (Nat.lt_of_succ_lt_succ hi))
  | app f u ihf ihu => exact congrArg₂ Raw.app (ihf ht.1 hρσ) (ihu ht.2 hρσ)

theorem rename_closed {t : Raw} (ht : Closed t) (ρ : Ren) :
    rename ρ t = t := by
  have h : rename ρ t = rename id t :=
    rename_congr_scoped ht (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (rename_id t)

def weaken (t : Raw) : Raw := rename Nat.succ t

theorem succ_respects (Γ : Ctx) (B : Ty) :
    RenRespects Γ (B :: Γ) Nat.succ := by
  intro i A h
  exact h

theorem weaken_typing {Γ : Ctx} {t : Raw} {A : Ty}
    (ht : HasType Γ t A) (B : Ty) : HasType (B :: Γ) (weaken t) A := by
  exact rename_typing (succ_respects Γ B) ht

def swap01 : Ren
  | 0 => 1
  | 1 => 0
  | i + 2 => i + 2

theorem swap01_respects (Γ : Ctx) (A B : Ty) :
    RenRespects (A :: B :: Γ) (B :: A :: Γ) swap01 := by
  intro i C h
  cases i with
  | zero => exact h
  | succ i =>
    cases i with
    | zero => exact h
    | succ i => exact h

theorem swap01_involutive (i : Nat) : swap01 (swap01 i) = i := by
  cases i with
  | zero => rfl
  | succ i =>
    cases i <;> rfl

theorem exchange_typing {Γ : Ctx} {t : Raw} {A B C : Ty}
    (ht : HasType (A :: B :: Γ) t C) :
    HasType (B :: A :: Γ) (rename swap01 t) C := by
  exact rename_typing (swap01_respects Γ A B) ht

theorem exchange_involutive (t : Raw) :
    rename swap01 (rename swap01 t) = t := by
  rw [rename_comp]
  have h : swap01 ∘ swap01 = id := funext swap01_involutive
  rw [h, rename_id]

end Lemmatheca.TypeTheory.STLC
