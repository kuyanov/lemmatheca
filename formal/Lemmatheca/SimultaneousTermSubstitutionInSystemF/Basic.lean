import Lemmatheca.TypeRenamingInSystemFTerms.Basic

/-! One-pass term substitution adjusts complete images at both kinds of binder. -/
namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Raw

abbrev Sub := Nat → Raw

/-- Type arity is first; only available source term positions constrain images. -/
def SubScoped (n k ℓ : Nat) (σ : Sub) : Prop :=
  ∀ i, i < k → RawScoped n ℓ (σ i)

def liftSub (σ : Sub) : Sub
  | 0 => .var 0
  | i + 1 => weaken (σ i)

/-- A type binder adds no term position and type weakens every complete image. -/
def typeLiftSub (σ : Sub) : Sub := fun i => typeWeaken (σ i)

def subst (σ : Sub) : Raw → Raw
  | .var i => σ i
  | .lam A t => .lam A (subst (liftSub σ) t)
  | .app f a => .app (subst σ f) (subst σ a)
  | .typeLam t => .typeLam (subst (typeLiftSub σ) t)
  | .typeApp t U => .typeApp (subst σ t) U

def renSub (ξ : Ren) : Sub := fun i => .var (ξ i)

def compSub (τ σ : Sub) : Sub := fun i => subst τ (σ i)

def singleSub (a : Raw) : Sub
  | 0 => a
  | i + 1 => .var i

/-- The body is first and the supplied term second. -/
def subst0 (t a : Raw) : Raw := subst (singleSub a) t

namespace SubScoped

theorem lift {n k ℓ : Nat} {σ : Sub} (hσ : SubScoped n k ℓ σ) :
    SubScoped n (k + 1) (ℓ + 1) (liftSub σ) := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ ℓ
  | succ i => exact (hσ i (Nat.lt_of_succ_lt_succ hi)).weaken

theorem typeLift {n k ℓ : Nat} {σ : Sub} (hσ : SubScoped n k ℓ σ) :
    SubScoped (n + 1) k ℓ (typeLiftSub σ) := by
  intro i hi
  exact (hσ i hi).typeWeaken

theorem singleSub {n k : Nat} {a : Raw} (ha : RawScoped n k a) :
    SubScoped n (k + 1) k (Raw.singleSub a) := by
  intro i hi
  cases i with
  | zero => exact ha
  | succ i => exact Nat.lt_of_succ_lt_succ hi

end SubScoped

theorem subst_congr_scoped {n k : Nat} {t : Raw} {σ τ : Sub}
    (ht : RawScoped n k t) (hστ : ∀ i, i < k → σ i = τ i) :
    subst σ t = subst τ t := by
  induction t generalizing n k σ τ with
  | var i => exact hστ i ht
  | lam A t ih =>
    apply congrArg (Raw.lam A)
    apply ih ht.2
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg weaken (hστ i (Nat.lt_of_succ_lt_succ hi))
  | app f a ihf iha => exact congrArg₂ Raw.app (ihf ht.1 hστ) (iha ht.2 hστ)
  | typeLam t ih =>
    apply congrArg Raw.typeLam
    exact ih ht (fun i hi => congrArg typeWeaken (hστ i hi))
  | typeApp t U ih => exact congrArg (fun u => Raw.typeApp u U) (ih ht.1 hστ)

theorem subst_congr {σ τ : Sub} (hστ : ∀ i, σ i = τ i) (t : Raw) :
    subst σ t = subst τ t := by
  have h : σ = τ := funext hστ
  rw [h]

theorem liftSub_id : liftSub Raw.var = Raw.var := by
  funext i
  cases i <;> rfl

theorem typeLiftSub_id : typeLiftSub Raw.var = Raw.var := by
  rfl

theorem subst_id (t : Raw) : subst Raw.var t = t := by
  induction t with
  | var i => rfl
  | lam A t ih => simp only [subst, liftSub_id, ih]
  | app f a ihf iha => simp only [subst, ihf, iha]
  | typeLam t ih => simp only [subst, typeLiftSub_id, ih]
  | typeApp t U ih => simp only [subst, ih]

theorem subst_term_closed {n : Nat} {t : Raw}
    (ht : RawScoped n 0 t) (σ : Sub) : subst σ t = t := by
  have h : subst σ t = subst Raw.var t :=
    subst_congr_scoped ht (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (subst_id t)

theorem rename_weaken (ξ : Ren) (a : Raw) :
    rename (liftRen ξ) (weaken a) = weaken (rename ξ a) := by
  change rename (liftRen ξ) (rename Nat.succ a) = rename Nat.succ (rename ξ a)
  rw [rename_comp, rename_comp, STLC.liftRen_succ]

theorem liftSub_precomp (σ : Sub) (ξ : Ren) :
    liftSub (σ ∘ ξ) = liftSub σ ∘ liftRen ξ := by
  funext i
  cases i <;> rfl

theorem typeLiftSub_precomp (σ : Sub) (ξ : Ren) :
    typeLiftSub (σ ∘ ξ) = typeLiftSub σ ∘ ξ := by
  rfl

theorem liftSub_map_rename (ξ : Ren) (σ : Sub) :
    liftSub (fun i => rename ξ (σ i)) =
      fun i => rename (liftRen ξ) (liftSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (rename_weaken ξ (σ i)).symm

theorem typeLiftSub_map_rename (ξ : Ren) (σ : Sub) :
    typeLiftSub (fun i => rename ξ (σ i)) =
      fun i => rename ξ (typeLiftSub σ i) := by
  funext i
  exact typeRename_rename Nat.succ ξ (σ i)

theorem subst_rename (σ : Sub) (ξ : Ren) (t : Raw) :
    subst σ (rename ξ t) = subst (σ ∘ ξ) t := by
  induction t generalizing σ ξ with
  | var i => rfl
  | lam A t ih => simp only [rename, subst, ih, liftSub_precomp]
  | app f a ihf iha => simp only [rename, subst, ihf, iha]
  | typeLam t ih => simp only [rename, subst, ih, typeLiftSub_precomp]
  | typeApp t U ih => simp only [rename, subst, ih]

theorem rename_subst (ξ : Ren) (σ : Sub) (t : Raw) :
    rename ξ (subst σ t) = subst (fun i => rename ξ (σ i)) t := by
  induction t generalizing ξ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, rename, ih, liftSub_map_rename]
  | app f a ihf iha => simp only [subst, rename, ihf, iha]
  | typeLam t ih => simp only [subst, rename, ih, typeLiftSub_map_rename]
  | typeApp t U ih => simp only [subst, rename, ih]

theorem subst_renSub (ξ : Ren) (t : Raw) :
    subst (renSub ξ) t = rename ξ t := by
  have h := subst_rename Raw.var ξ t
  change subst Raw.var (rename ξ t) = subst (renSub ξ) t at h
  rw [subst_id] at h
  exact h.symm

theorem subst_lift_weaken (σ : Sub) (t : Raw) :
    subst (liftSub σ) (weaken t) = weaken (subst σ t) := by
  unfold weaken
  rw [subst_rename, rename_subst]
  rfl

theorem liftSub_map_typeRename (ρ : Ren) (σ : Sub) :
    liftSub (fun i => typeRename ρ (σ i)) =
      fun i => typeRename ρ (liftSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (typeRename_rename ρ Nat.succ (σ i)).symm

theorem typeLiftSub_map_typeRename (ρ : Ren) (σ : Sub) :
    typeLiftSub (fun i => typeRename ρ (σ i)) =
      fun i => typeRename (liftRen ρ) (typeLiftSub σ i) := by
  funext i
  exact (typeRename_typeWeaken ρ (σ i)).symm

theorem typeRename_subst (ρ : Ren) (σ : Sub) (t : Raw) :
    typeRename ρ (subst σ t) =
      subst (fun i => typeRename ρ (σ i)) (typeRename ρ t) := by
  induction t generalizing ρ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, typeRename, ih, liftSub_map_typeRename]
  | app f a ihf iha => simp only [subst, typeRename, ihf, iha]
  | typeLam t ih => simp only [subst, typeRename, ih, typeLiftSub_map_typeRename]
  | typeApp t U ih => simp only [subst, typeRename, ih]

theorem liftSub_comp (τ σ : Sub) :
    liftSub (compSub τ σ) = compSub (liftSub τ) (liftSub σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (subst_lift_weaken τ (σ i)).symm

theorem typeLiftSub_comp (τ σ : Sub) :
    typeLiftSub (compSub τ σ) = compSub (typeLiftSub τ) (typeLiftSub σ) := by
  funext i
  exact typeRename_subst Nat.succ τ (σ i)

theorem subst_comp (τ σ : Sub) (t : Raw) :
    subst τ (subst σ t) = subst (compSub τ σ) t := by
  induction t generalizing τ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, ih, liftSub_comp]
  | app f a ihf iha => simp only [subst, ihf, iha]
  | typeLam t ih => simp only [subst, ih, typeLiftSub_comp]
  | typeApp t U ih => simp only [subst, ih]

theorem compSub_id_left (σ : Sub) : compSub Raw.var σ = σ := by
  funext i
  exact subst_id (σ i)

theorem compSub_id_right (σ : Sub) : compSub σ Raw.var = σ := by
  rfl

theorem compSub_assoc (υ τ σ : Sub) :
    compSub (compSub υ τ) σ = compSub υ (compSub τ σ) := by
  funext i
  exact (subst_comp υ τ (σ i)).symm

theorem subst0_weaken (t a : Raw) : subst0 (weaken t) a = t := by
  unfold subst0 weaken
  rw [subst_rename]
  change subst Raw.var t = t
  exact subst_id t

theorem rename_subst0 (ξ : Ren) (t a : Raw) :
    rename ξ (subst0 t a) = subst0 (rename (liftRen ξ) t) (rename ξ a) := by
  unfold subst0
  rw [rename_subst, subst_rename]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem typeRename_subst0 (ρ : Ren) (t a : Raw) :
    typeRename ρ (subst0 t a) = subst0 (typeRename ρ t) (typeRename ρ a) := by
  unfold subst0
  rw [typeRename_subst]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem subst_subst0 (σ : Sub) (t a : Raw) :
    subst σ (subst0 t a) = subst0 (subst (liftSub σ) t) (subst σ a) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  apply subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ i => exact (subst0_weaken (σ i) (subst σ a)).symm

end Raw

namespace RawScoped

theorem subst {n k ℓ : Nat} {t : Raw} {σ : Raw.Sub}
    (ht : RawScoped n k t) (hσ : Raw.SubScoped n k ℓ σ) :
    RawScoped n ℓ (Raw.subst σ t) := by
  induction t generalizing n k ℓ σ with
  | var i => exact hσ i ht
  | lam A t ih => exact ⟨ht.1, ih ht.2 hσ.lift⟩
  | app f a ihf iha => exact ⟨ihf ht.1 hσ, iha ht.2 hσ⟩
  | typeLam t ih => exact ih ht hσ.typeLift
  | typeApp t U ih => exact ⟨ih ht.1 hσ, ht.2⟩

theorem subst0 {n k : Nat} {t a : Raw}
    (ht : RawScoped n (k + 1) t) (ha : RawScoped n k a) :
    RawScoped n k (Raw.subst0 t a) := by
  exact ht.subst (Raw.SubScoped.singleSub ha)

end RawScoped

/-- Only actual source lookups require typed images; target WF is separate. -/
def SubRespects (n : Nat) (Γ Δ : Ctx) (σ : Raw.Sub) : Prop :=
  ∀ {i A}, Γ[i]? = some A → HasType n Δ (σ i) A

namespace SubRespects

theorem nil (n : Nat) (Δ : Ctx) (σ : Raw.Sub) :
    SubRespects n [] Δ σ := by
  intro i A h
  cases h

theorem identity {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    SubRespects n Γ Γ Raw.var := by
  intro i A h
  exact HasType.var hΓ h

theorem renSub {n : Nat} {Γ Δ : Ctx} {ξ : Ren}
    (hξ : RenRespects Γ Δ ξ) (hΔ : WF n Δ) :
    SubRespects n Γ Δ (Raw.renSub ξ) := by
  intro i A h
  exact HasType.var hΔ (hξ h)

theorem lift {n : Nat} {Γ Δ : Ctx} {σ : Raw.Sub} {B : Ty}
    (hσ : SubRespects n Γ Δ σ) (hΔ : WF n Δ) (hB : Scoped n B) :
    SubRespects n (B :: Γ) (B :: Δ) (Raw.liftSub σ) := by
  intro i A h
  cases i with
  | zero =>
    cases h
    exact HasType.var ⟨hB, hΔ⟩ rfl
  | succ i => exact (hσ h).weaken hB

theorem typeLift {n : Nat} {Γ Δ : Ctx} {σ : Raw.Sub}
    (hσ : SubRespects n Γ Δ σ) :
    SubRespects (n + 1) (Γ.map Ty.weaken) (Δ.map Ty.weaken)
      (Raw.typeLiftSub σ) := by
  intro i A h
  simp only [List.getElem?_map] at h
  cases hi : Γ[i]? with
  | none => simp only [hi, Option.map_none, reduceCtorEq] at h
  | some B =>
    have hB : Ty.weaken B = A := by
      simpa only [hi, Option.map_some, Option.some.injEq] using h
    subst A
    exact (hσ hi).typeWeaken

theorem singleSub {n : Nat} {Γ : Ctx} {a : Raw} {A : Ty}
    (ha : HasType n Γ a A) :
    SubRespects n (A :: Γ) Γ (Raw.singleSub a) := by
  intro i B h
  cases i with
  | zero =>
    cases h
    exact ha
  | succ i => exact HasType.var ha.contextWF h

end SubRespects

namespace HasType

theorem subst {n : Nat} {Γ Δ : Ctx} {σ : Raw.Sub} {t : Raw} {A : Ty}
    (ht : HasType n Γ t A) (hσ : SubRespects n Γ Δ σ) (hΔ : WF n Δ) :
    HasType n Δ (Raw.subst σ t) A := by
  induction ht generalizing Δ σ with
  | var _ hi => exact hσ hi
  | lam hB _ ih => exact HasType.lam hB (ih (hσ.lift hΔ hB) ⟨hB, hΔ⟩)
  | app _ _ ihf iha => exact HasType.app (ihf hσ hΔ) (iha hσ hΔ)
  | typeLam _ ih =>
    exact HasType.typeLam (ih hσ.typeLift ((WF.weaken_iff _ _).mpr hΔ))
  | typeApp _ hU ih => exact HasType.typeApp (ih hσ hΔ) hU

theorem subst0 {n : Nat} {Γ : Ctx} {t a : Raw} {A B : Ty}
    (ht : HasType n (A :: Γ) t B) (ha : HasType n Γ a A) :
    HasType n Γ (Raw.subst0 t a) B := by
  exact ht.subst (SubRespects.singleSub ha) ha.contextWF

end HasType

namespace SubRespects

theorem comp {n : Nat} {Γ Δ Θ : Ctx} {σ τ : Raw.Sub}
    (hτ : SubRespects n Δ Θ τ) (hσ : SubRespects n Γ Δ σ) (hΘ : WF n Θ) :
    SubRespects n Γ Θ (Raw.compSub τ σ) := by
  intro i A h
  exact (hσ h).subst hτ hΘ

end SubRespects

end Lemmatheca.TypeTheory.SystemF
