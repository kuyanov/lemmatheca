import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Basic

/-! Term-index renaming preserves all type trees and lifts only at term binders. -/
namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Raw

/-- A type abstraction introduces no term position, so it keeps the same map. -/
def rename (ρ : Ren) : Raw → Raw
  | .var i => .var (ρ i)
  | .lam A t => .lam A (rename (liftRen ρ) t)
  | .app f a => .app (rename ρ f) (rename ρ a)
  | .typeLam t => .typeLam (rename ρ t)
  | .typeApp t U => .typeApp (rename ρ t) U

theorem rename_congr_scoped {n k : Nat} {t : Raw} {ρ σ : Ren}
    (ht : RawScoped n k t) (hρσ : ∀ i, i < k → ρ i = σ i) :
    rename ρ t = rename σ t := by
  induction t generalizing n k ρ σ with
  | var i => exact congrArg Raw.var (hρσ i ht)
  | lam A t ih =>
    apply congrArg (Raw.lam A)
    apply ih ht.2
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (hρσ i (Nat.lt_of_succ_lt_succ hi))
  | app f a ihf iha => exact congrArg₂ Raw.app (ihf ht.1 hρσ) (iha ht.2 hρσ)
  | typeLam t ih => exact congrArg Raw.typeLam (ih ht hρσ)
  | typeApp t U ih => exact congrArg (fun u => Raw.typeApp u U) (ih ht.1 hρσ)

theorem rename_congr {ρ σ : Ren} (hρσ : ∀ i, ρ i = σ i) (t : Raw) :
    rename ρ t = rename σ t := by
  have h : ρ = σ := funext hρσ
  rw [h]

theorem rename_id (t : Raw) : rename id t = t := by
  induction t with
  | var i => rfl
  | lam A t ih => simp only [rename, STLC.liftRen_id, ih]
  | app f a ihf iha => simp only [rename, ihf, iha]
  | typeLam t ih => simp only [rename, ih]
  | typeApp t U ih => simp only [rename, ih]

theorem rename_comp (σ ρ : Ren) (t : Raw) :
    rename σ (rename ρ t) = rename (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var i => rfl
  | lam A t ih => simp only [rename, ih, STLC.liftRen_comp]
  | app f a ihf iha => simp only [rename, ihf, iha]
  | typeLam t ih => simp only [rename, ih]
  | typeApp t U ih => simp only [rename, ih]

theorem rename_term_closed {n : Nat} {t : Raw}
    (ht : RawScoped n 0 t) (ρ : Ren) : rename ρ t = t := by
  have h : rename ρ t = rename id t :=
    rename_congr_scoped ht (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (rename_id t)

/-- Insert one newest outer term position; all written types remain unchanged. -/
def weaken (t : Raw) : Raw := rename Nat.succ t

theorem exchange_involutive (t : Raw) :
    rename STLC.swap01 (rename STLC.swap01 t) = t := by
  have h : STLC.swap01 ∘ STLC.swap01 = id := funext STLC.swap01_involutive
  rw [rename_comp, h, rename_id]

end Raw

namespace RawScoped

theorem rename {n k ℓ : Nat} {t : Raw} {ρ : Ren}
    (ht : RawScoped n k t) (hρ : Ty.Bounded k ℓ ρ) :
    RawScoped n ℓ (Raw.rename ρ t) := by
  induction t generalizing n k ℓ ρ with
  | var i => exact hρ i ht
  | lam A t ih => exact ⟨ht.1, ih ht.2 hρ.lift⟩
  | app f a ihf iha => exact ⟨ihf ht.1 hρ, iha ht.2 hρ⟩
  | typeLam t ih => exact ih ht hρ
  | typeApp t U ih => exact ⟨ih ht.1 hρ, ht.2⟩

theorem weaken {n k : Nat} {t : Raw} (ht : RawScoped n k t) :
    RawScoped n (k + 1) (Raw.weaken t) := by
  exact ht.rename (Ty.Bounded.succ k)

end RawScoped

/-- Every present source lookup must land at the same literal type tree. -/
def RenRespects (Γ Δ : Ctx) (ρ : Ren) : Prop :=
  ∀ {i A}, Γ[i]? = some A → Δ[ρ i]? = some A

namespace RenRespects

theorem nil (Δ : Ctx) (ρ : Ren) : RenRespects [] Δ ρ := by
  intro i A h
  cases h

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

theorem bounded {Γ Δ : Ctx} {ρ : Ren} (hρ : RenRespects Γ Δ ρ) :
    Ty.Bounded Γ.length Δ.length ρ := by
  intro i hi
  have h : Γ[i]? = some (Γ[i]'hi) := List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩
  exact (List.getElem?_eq_some_iff.mp (hρ h)).1

/-- A type binder maps the types in both contexts, but adds no term position. -/
theorem map_weaken {Γ Δ : Ctx} {ρ : Ren} (hρ : RenRespects Γ Δ ρ) :
    RenRespects (Γ.map Ty.weaken) (Δ.map Ty.weaken) ρ := by
  intro i A h
  simp only [List.getElem?_map] at h ⊢
  cases hi : Γ[i]? with
  | none => simp only [hi, Option.map_none, reduceCtorEq] at h
  | some B =>
    have hB : Ty.weaken B = A := by simpa only [hi, Option.map_some, Option.some.injEq] using h
    rw [hρ hi]
    exact congrArg some hB

theorem succ (Γ : Ctx) (B : Ty) : RenRespects Γ (B :: Γ) Nat.succ := by
  intro i A h
  exact h

theorem swap01 (Γ : Ctx) (A B : Ty) :
    RenRespects (A :: B :: Γ) (B :: A :: Γ) STLC.swap01 := by
  intro i C h
  cases i with
  | zero => exact h
  | succ i =>
    cases i with
    | zero => exact h
    | succ i => exact h

end RenRespects

namespace HasType

/-- Lookup transport alone cannot check unused target assumptions. -/
theorem rename {n : Nat} {Γ Δ : Ctx} {ρ : Ren} {t : Raw} {A : Ty}
    (ht : HasType n Γ t A) (hρ : RenRespects Γ Δ ρ) (hΔ : WF n Δ) :
    HasType n Δ (Raw.rename ρ t) A := by
  induction ht generalizing Δ ρ with
  | var _ hi => exact HasType.var hΔ (hρ hi)
  | lam hB _ ih => exact HasType.lam hB (ih (hρ.lift _) ⟨hB, hΔ⟩)
  | app _ _ ihf iha => exact HasType.app (ihf hρ hΔ) (iha hρ hΔ)
  | typeLam _ ih =>
    exact HasType.typeLam (ih hρ.map_weaken ((WF.weaken_iff _ _).mpr hΔ))
  | typeApp _ hU ih => exact HasType.typeApp (ih hρ hΔ) hU

theorem weaken {n : Nat} {Γ : Ctx} {t : Raw} {A B : Ty}
    (ht : HasType n Γ t A) (hB : Scoped n B) :
    HasType n (B :: Γ) (Raw.weaken t) A := by
  exact ht.rename (RenRespects.succ Γ B) ⟨hB, ht.contextWF⟩

theorem exchange {n : Nat} {Γ : Ctx} {t : Raw} {A B C : Ty}
    (ht : HasType n (A :: B :: Γ) t C) :
    HasType n (B :: A :: Γ) (Raw.rename STLC.swap01 t) C := by
  have hΓ := ht.contextWF
  exact ht.rename (RenRespects.swap01 Γ A B) ⟨hΓ.2.1, hΓ.1, hΓ.2.2⟩

end HasType

end Lemmatheca.TypeTheory.SystemF
