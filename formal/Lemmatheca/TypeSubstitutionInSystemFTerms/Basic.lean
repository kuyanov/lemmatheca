import Lemmatheca.SimultaneousTermSubstitutionInSystemF.Basic

/-! Type substitution changes every annotation and supplied type, fixing term positions. -/
namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Raw

/-- A term binder keeps the type images; only a type binder lifts them. -/
def typeSubst (τ : Ty.Sub) : Raw → Raw
  | .var i => .var i
  | .lam A t => .lam (Ty.subst τ A) (typeSubst τ t)
  | .app f a => .app (typeSubst τ f) (typeSubst τ a)
  | .typeLam t => .typeLam (typeSubst (Ty.liftSub τ) t)
  | .typeApp t U => .typeApp (typeSubst τ t) (Ty.subst τ U)

theorem typeSubst_congr_scoped {n k : Nat} {t : Raw} {τ υ : Ty.Sub}
    (ht : RawScoped n k t) (hτυ : ∀ i, i < n → τ i = υ i) :
    typeSubst τ t = typeSubst υ t := by
  induction t generalizing n k τ υ with
  | var i => rfl
  | lam A t ih =>
    exact congrArg₂ Raw.lam (Ty.subst_congr_scoped ht.1 hτυ) (ih ht.2 hτυ)
  | app f a ihf iha => exact congrArg₂ Raw.app (ihf ht.1 hτυ) (iha ht.2 hτυ)
  | typeLam t ih =>
    apply congrArg Raw.typeLam
    apply ih ht
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg Ty.weaken (hτυ i (Nat.lt_of_succ_lt_succ hi))
  | typeApp t U ih =>
    exact congrArg₂ Raw.typeApp (ih ht.1 hτυ) (Ty.subst_congr_scoped ht.2 hτυ)

theorem typeSubst_congr {τ υ : Ty.Sub} (hτυ : ∀ i, τ i = υ i) (t : Raw) :
    typeSubst τ t = typeSubst υ t := by
  have h : τ = υ := funext hτυ
  rw [h]

theorem typeRename_typeSubst (ρ : Ren) (τ : Ty.Sub) (t : Raw) :
    typeRename ρ (typeSubst τ t) =
      typeSubst (fun i => Ty.rename ρ (τ i)) t := by
  induction t generalizing ρ τ with
  | var i => rfl
  | lam A t ih => simp only [typeSubst, typeRename, Ty.rename_subst, ih]
  | app f a ihf iha => simp only [typeSubst, typeRename, ihf, iha]
  | typeLam t ih => simp only [typeSubst, typeRename, ih, Ty.liftSub_map_rename]
  | typeApp t U ih => simp only [typeSubst, typeRename, Ty.rename_subst, ih]

theorem typeSubst_typeRename (τ : Ty.Sub) (ρ : Ren) (t : Raw) :
    typeSubst τ (typeRename ρ t) = typeSubst (τ ∘ ρ) t := by
  induction t generalizing τ ρ with
  | var i => rfl
  | lam A t ih => simp only [typeRename, typeSubst, Ty.subst_rename, ih]
  | app f a ihf iha => simp only [typeRename, typeSubst, ihf, iha]
  | typeLam t ih => simp only [typeRename, typeSubst, ih, Ty.liftSub_precomp]
  | typeApp t U ih => simp only [typeRename, typeSubst, Ty.subst_rename, ih]

theorem typeSubst_renSub (ρ : Ren) (t : Raw) :
    typeSubst (Ty.renSub ρ) t = typeRename ρ t := by
  induction t generalizing ρ with
  | var i => rfl
  | lam A t ih => simp only [typeSubst, typeRename, Ty.subst_renSub, ih]
  | app f a ihf iha => simp only [typeSubst, typeRename, ihf, iha]
  | typeLam t ih => simp only [typeSubst, typeRename, Ty.liftSub_renSub, ih]
  | typeApp t U ih => simp only [typeSubst, typeRename, Ty.subst_renSub, ih]

theorem typeSubst_lift_typeWeaken (τ : Ty.Sub) (t : Raw) :
    typeSubst (Ty.liftSub τ) (typeWeaken t) = typeWeaken (typeSubst τ t) := by
  unfold typeWeaken
  rw [typeSubst_typeRename, typeRename_typeSubst]
  rfl

theorem typeSubst_id (t : Raw) : typeSubst Ty.var t = t := by
  change typeSubst (Ty.renSub id) t = t
  rw [typeSubst_renSub, typeRename_id]

theorem typeSubst_type_closed {k : Nat} {t : Raw}
    (ht : RawScoped 0 k t) (τ : Ty.Sub) : typeSubst τ t = t := by
  have h : typeSubst τ t = typeSubst Ty.var t :=
    typeSubst_congr_scoped ht (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (typeSubst_id t)

theorem typeSubst_comp (υ τ : Ty.Sub) (t : Raw) :
    typeSubst υ (typeSubst τ t) = typeSubst (Ty.compSub υ τ) t := by
  induction t generalizing υ τ with
  | var i => rfl
  | lam A t ih => simp only [typeSubst, Ty.subst_comp, ih]
  | app f a ihf iha => simp only [typeSubst, ihf, iha]
  | typeLam t ih => simp only [typeSubst, ih, Ty.liftSub_comp]
  | typeApp t U ih => simp only [typeSubst, Ty.subst_comp, ih]

theorem typeSubst_rename (τ : Ty.Sub) (ξ : Ren) (t : Raw) :
    typeSubst τ (rename ξ t) = rename ξ (typeSubst τ t) := by
  induction t generalizing τ ξ with
  | var i => rfl
  | lam A t ih => simp only [rename, typeSubst, ih]
  | app f a ihf iha => simp only [rename, typeSubst, ihf, iha]
  | typeLam t ih => simp only [rename, typeSubst, ih]
  | typeApp t U ih => simp only [rename, typeSubst, ih]

theorem liftSub_map_typeSubst (τ : Ty.Sub) (σ : Sub) :
    liftSub (fun i => typeSubst τ (σ i)) =
      fun i => typeSubst τ (liftSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (typeSubst_rename τ Nat.succ (σ i)).symm

theorem typeLiftSub_map_typeSubst (τ : Ty.Sub) (σ : Sub) :
    typeLiftSub (fun i => typeSubst τ (σ i)) =
      fun i => typeSubst (Ty.liftSub τ) (typeLiftSub σ i) := by
  funext i
  exact (typeSubst_lift_typeWeaken τ (σ i)).symm

theorem typeSubst_subst (τ : Ty.Sub) (σ : Sub) (t : Raw) :
    typeSubst τ (subst σ t) =
      subst (fun i => typeSubst τ (σ i)) (typeSubst τ t) := by
  induction t generalizing τ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, typeSubst, ih, liftSub_map_typeSubst]
  | app f a ihf iha => simp only [subst, typeSubst, ihf, iha]
  | typeLam t ih => simp only [subst, typeSubst, ih, typeLiftSub_map_typeSubst]
  | typeApp t U ih => simp only [subst, typeSubst, ih]

/-- Type opening takes the raw body first and the supplied type second. -/
def typeSubst0 (t : Raw) (U : Ty) : Raw := typeSubst (Ty.singleSub U) t

theorem typeSubst0_typeWeaken (t : Raw) (U : Ty) :
    typeSubst0 (typeWeaken t) U = t := by
  unfold typeSubst0 typeWeaken
  rw [typeSubst_typeRename]
  change typeSubst Ty.var t = t
  exact typeSubst_id t

theorem typeRename_typeSubst0 (ρ : Ren) (t : Raw) (U : Ty) :
    typeRename ρ (typeSubst0 t U) =
      typeSubst0 (typeRename (liftRen ρ) t) (Ty.rename ρ U) := by
  unfold typeSubst0
  rw [typeRename_typeSubst, typeSubst_typeRename]
  apply typeSubst_congr
  intro i
  cases i <;> rfl

theorem typeSubst_typeSubst0 (τ : Ty.Sub) (t : Raw) (U : Ty) :
    typeSubst τ (typeSubst0 t U) =
      typeSubst0 (typeSubst (Ty.liftSub τ) t) (Ty.subst τ U) := by
  unfold typeSubst0
  rw [typeSubst_comp, typeSubst_comp]
  apply typeSubst_congr
  intro i
  cases i with
  | zero => rfl
  | succ i => exact (Ty.subst0_weaken (τ i) (Ty.subst τ U)).symm

theorem typeSubst_subst0 (τ : Ty.Sub) (t a : Raw) :
    typeSubst τ (subst0 t a) = subst0 (typeSubst τ t) (typeSubst τ a) := by
  unfold subst0
  rw [typeSubst_subst]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem typeSubst0_subst_typeLift (σ : Sub) (t : Raw) (U : Ty) :
    typeSubst0 (subst (typeLiftSub σ) t) U = subst σ (typeSubst0 t U) := by
  unfold typeSubst0
  rw [typeSubst_subst]
  apply subst_congr
  intro i
  exact typeSubst0_typeWeaken (σ i) U

end Raw

namespace RawScoped

theorem typeSubst {n m k : Nat} {t : Raw} {τ : Ty.Sub}
    (ht : RawScoped n k t) (hτ : Ty.SubScoped n m τ) :
    RawScoped m k (Raw.typeSubst τ t) := by
  induction t generalizing n m k τ with
  | var i => exact ht
  | lam A t ih => exact ⟨ht.1.subst hτ, ih ht.2 hτ⟩
  | app f a ihf iha => exact ⟨ihf ht.1 hτ, iha ht.2 hτ⟩
  | typeLam t ih => exact ih ht hτ.lift
  | typeApp t U ih => exact ⟨ih ht.1 hτ, ht.2.subst hτ⟩

theorem typeSubst0 {n k : Nat} {t : Raw} {U : Ty}
    (ht : RawScoped (n + 1) k t) (hU : Scoped n U) :
    RawScoped n k (Raw.typeSubst0 t U) := by
  exact ht.typeSubst (Ty.singleSub_scoped hU)

end RawScoped

namespace WF

theorem typeSubst {n m : Nat} {Γ : Ctx} {τ : Ty.Sub}
    (hΓ : WF n Γ) (hτ : Ty.SubScoped n m τ) :
    WF m (Γ.map (Ty.subst τ)) := by
  induction Γ with
  | nil => trivial
  | cons A Γ ih => exact ⟨hΓ.1.subst hτ, ih hΓ.2⟩

end WF

namespace Ctx

theorem subst_weaken (τ : Ty.Sub) (Γ : Ctx) :
    (Γ.map Ty.weaken).map (Ty.subst (Ty.liftSub τ)) =
      (Γ.map (Ty.subst τ)).map Ty.weaken := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp only [List.map_cons, Ty.subst_lift_weaken, ih]

theorem subst0_weaken (Γ : Ctx) (U : Ty) :
    (Γ.map Ty.weaken).map (Ty.subst (Ty.singleSub U)) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    change Ty.subst0 (Ty.weaken A) U :: _ = A :: Γ
    rw [Ty.subst0_weaken, ih]

end Ctx

namespace HasType

theorem typeSubst {n m : Nat} {Γ : Ctx} {t : Raw} {A : Ty} {τ : Ty.Sub}
    (ht : HasType n Γ t A) (hτ : Ty.SubScoped n m τ) :
    HasType m (Γ.map (Ty.subst τ)) (Raw.typeSubst τ t) (Ty.subst τ A) := by
  induction ht generalizing m τ with
  | var hΓ hi =>
    apply HasType.var (hΓ.typeSubst hτ)
    simp only [List.getElem?_map, hi, Option.map_some]
  | lam hB _ ih => exact HasType.lam (hB.subst hτ) (ih hτ)
  | app _ _ ihf iha => exact HasType.app (ihf hτ) (iha hτ)
  | typeLam _ ih =>
    apply HasType.typeLam
    simpa only [Ctx.subst_weaken] using ih hτ.lift
  | typeApp _ hU ih =>
    have h := HasType.typeApp (ih hτ) (hU.subst hτ)
    simpa only [Raw.typeSubst, Ty.subst_subst0] using h

theorem typeSubst0 {n : Nat} {Γ : Ctx} {t : Raw} {A U : Ty}
    (ht : HasType (n + 1) (Γ.map Ty.weaken) t A) (hU : Scoped n U) :
    HasType n Γ (Raw.typeSubst0 t U) (Ty.subst0 A U) := by
  have h := ht.typeSubst (Ty.singleSub_scoped hU)
  simpa only [Ctx.subst0_weaken, Raw.typeSubst0, Ty.subst0] using h

end HasType

namespace SubRespects

theorem typeSubst {n m : Nat} {Γ Δ : Ctx} {σ : Raw.Sub} {τ : Ty.Sub}
    (hσ : SubRespects n Γ Δ σ) (hτ : Ty.SubScoped n m τ) :
    SubRespects m (Γ.map (Ty.subst τ)) (Δ.map (Ty.subst τ))
      (fun i => Raw.typeSubst τ (σ i)) := by
  intro i A h
  simp only [List.getElem?_map] at h
  cases hi : Γ[i]? with
  | none => simp only [hi, Option.map_none, reduceCtorEq] at h
  | some B =>
    have hB : Ty.subst τ B = A := by
      simpa only [hi, Option.map_some, Option.some.injEq] using h
    subst A
    exact (hσ hi).typeSubst hτ

end SubRespects

end Lemmatheca.TypeTheory.SystemF
