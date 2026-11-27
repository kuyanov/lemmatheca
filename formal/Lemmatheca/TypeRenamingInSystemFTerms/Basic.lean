import Lemmatheca.TermRenamingAndWeakeningInSystemF.Basic

/-! Type-index renaming changes every written type and lifts only at type binders. -/
namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Raw

/-- Term binders keep the type map; type binders lift it. -/
def typeRename (ρ : Ren) : Raw → Raw
  | .var i => .var i
  | .lam A t => .lam (Ty.rename ρ A) (typeRename ρ t)
  | .app f a => .app (typeRename ρ f) (typeRename ρ a)
  | .typeLam t => .typeLam (typeRename (liftRen ρ) t)
  | .typeApp t U => .typeApp (typeRename ρ t) (Ty.rename ρ U)

theorem typeRename_congr_scoped {n k : Nat} {t : Raw} {ρ σ : Ren}
    (ht : RawScoped n k t) (hρσ : ∀ i, i < n → ρ i = σ i) :
    typeRename ρ t = typeRename σ t := by
  induction t generalizing n k ρ σ with
  | var i => rfl
  | lam A t ih =>
    exact congrArg₂ Raw.lam (Ty.rename_congr_scoped ht.1 hρσ) (ih ht.2 hρσ)
  | app f a ihf iha => exact congrArg₂ Raw.app (ihf ht.1 hρσ) (iha ht.2 hρσ)
  | typeLam t ih =>
    apply congrArg Raw.typeLam
    apply ih ht
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (hρσ i (Nat.lt_of_succ_lt_succ hi))
  | typeApp t U ih =>
    exact congrArg₂ Raw.typeApp (ih ht.1 hρσ) (Ty.rename_congr_scoped ht.2 hρσ)

theorem typeRename_congr {ρ σ : Ren} (hρσ : ∀ i, ρ i = σ i) (t : Raw) :
    typeRename ρ t = typeRename σ t := by
  have h : ρ = σ := funext hρσ
  rw [h]

theorem typeRename_id (t : Raw) : typeRename id t = t := by
  induction t with
  | var i => rfl
  | lam A t ih => simp only [typeRename, Ty.rename_id, ih]
  | app f a ihf iha => simp only [typeRename, ihf, iha]
  | typeLam t ih => simp only [typeRename, STLC.liftRen_id, ih]
  | typeApp t U ih => simp only [typeRename, Ty.rename_id, ih]

theorem typeRename_comp (σ ρ : Ren) (t : Raw) :
    typeRename σ (typeRename ρ t) = typeRename (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var i => rfl
  | lam A t ih => simp only [typeRename, Ty.rename_comp, ih]
  | app f a ihf iha => simp only [typeRename, ihf, iha]
  | typeLam t ih => simp only [typeRename, ih, STLC.liftRen_comp]
  | typeApp t U ih => simp only [typeRename, Ty.rename_comp, ih]

theorem typeRename_type_closed {k : Nat} {t : Raw}
    (ht : RawScoped 0 k t) (ρ : Ren) : typeRename ρ t = t := by
  have h : typeRename ρ t = typeRename id t :=
    typeRename_congr_scoped ht (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (typeRename_id t)

/-- Insert one newest outer type position throughout annotations and arguments. -/
def typeWeaken (t : Raw) : Raw := typeRename Nat.succ t

theorem typeRename_typeWeaken (ρ : Ren) (t : Raw) :
    typeRename (liftRen ρ) (typeWeaken t) = typeWeaken (typeRename ρ t) := by
  change typeRename (liftRen ρ) (typeRename Nat.succ t) =
    typeRename Nat.succ (typeRename ρ t)
  rw [typeRename_comp, typeRename_comp, STLC.liftRen_succ]

theorem typeRename_rename (ρ ξ : Ren) (t : Raw) :
    typeRename ρ (rename ξ t) = rename ξ (typeRename ρ t) := by
  induction t generalizing ρ ξ with
  | var i => rfl
  | lam A t ih => simp only [typeRename, rename, ih]
  | app f a ihf iha => simp only [typeRename, rename, ihf, iha]
  | typeLam t ih => simp only [typeRename, rename, ih]
  | typeApp t U ih => simp only [typeRename, rename, ih]

end Raw

namespace RawScoped

theorem typeRename {n m k : Nat} {t : Raw} {ρ : Ren}
    (ht : RawScoped n k t) (hρ : Ty.Bounded n m ρ) :
    RawScoped m k (Raw.typeRename ρ t) := by
  induction t generalizing n m k ρ with
  | var i => exact ht
  | lam A t ih => exact ⟨ht.1.rename hρ, ih ht.2 hρ⟩
  | app f a ihf iha => exact ⟨ihf ht.1 hρ, iha ht.2 hρ⟩
  | typeLam t ih => exact ih ht hρ.lift
  | typeApp t U ih => exact ⟨ih ht.1 hρ, ht.2.rename hρ⟩

theorem typeWeaken {n k : Nat} {t : Raw} (ht : RawScoped n k t) :
    RawScoped (n + 1) k (Raw.typeWeaken t) := by
  exact ht.typeRename (Ty.Bounded.succ n)

end RawScoped

namespace WF

theorem typeRename {n m : Nat} {Γ : Ctx} {ρ : Ren}
    (hΓ : WF n Γ) (hρ : Ty.Bounded n m ρ) :
    WF m (Γ.map (Ty.rename ρ)) := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih => exact ⟨hΓ.1.rename hρ, ih hΓ.2⟩

end WF

namespace Ctx

/-- The exact contexts needed when renaming a type-abstraction premise agree. -/
theorem rename_weaken (ρ : Ren) (Γ : Ctx) :
    (Γ.map Ty.weaken).map (Ty.rename (liftRen ρ)) =
      (Γ.map (Ty.rename ρ)).map Ty.weaken := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp only [List.map_cons, Ty.rename_weaken, ih]

end Ctx

namespace HasType

theorem typeRename {n m : Nat} {Γ : Ctx} {t : Raw} {A : Ty} {ρ : Ren}
    (ht : HasType n Γ t A) (hρ : Ty.Bounded n m ρ) :
    HasType m (Γ.map (Ty.rename ρ)) (Raw.typeRename ρ t) (Ty.rename ρ A) := by
  induction ht generalizing m ρ with
  | var hΓ hi =>
    apply HasType.var (hΓ.typeRename hρ)
    simp only [List.getElem?_map, hi, Option.map_some]
  | lam hA _ ih => exact HasType.lam (hA.rename hρ) (ih hρ)
  | app _ _ ihf iha => exact HasType.app (ihf hρ) (iha hρ)
  | typeLam _ ih =>
    apply HasType.typeLam
    simpa only [Ctx.rename_weaken] using ih hρ.lift
  | typeApp _ hU ih =>
    rw [Ty.rename_subst0]
    exact HasType.typeApp (ih hρ) (hU.rename hρ)

theorem typeWeaken {n : Nat} {Γ : Ctx} {t : Raw} {A : Ty}
    (ht : HasType n Γ t A) :
    HasType (n + 1) (Γ.map Ty.weaken) (Raw.typeWeaken t) (Ty.weaken A) := by
  exact ht.typeRename (Ty.Bounded.succ n)

end HasType

end Lemmatheca.TypeTheory.SystemF
