import Lemmatheca.RenamingAndWeakeningForSimplyTypedLambdaTerms.Renaming

/-! Open simultaneous substitution on the existing pure-arrow raw STLC syntax. -/
namespace Lemmatheca.TypeTheory.STLC

abbrev Sub := Nat → Raw

def SubRespects (Γ Δ : Ctx) (σ : Sub) : Prop :=
  ∀ {i A}, Lookup Γ i A → HasType Δ (σ i) A

def liftSub (σ : Sub) : Sub
  | 0 => .var 0
  | i + 1 => weaken (σ i)

def subst (σ : Sub) : Raw → Raw
  | .var i => σ i
  | .lam A t => .lam A (subst (liftSub σ) t)
  | .app f u => .app (subst σ f) (subst σ u)

def renSub (ρ : Ren) : Sub := fun i => .var (ρ i)

/-- A notation-level alias for the existing raw variable constructor. -/
abbrev idSub : Sub := Raw.var

def compSub (τ σ : Sub) : Sub := fun i => subst τ (σ i)

def singleSub (u : Raw) : Sub
  | 0 => u
  | i + 1 => .var i

def subst0 (t u : Raw) : Raw := subst (singleSub u) t

namespace SubRespects

theorem lift {Γ Δ : Ctx} {σ : Sub} (hσ : SubRespects Γ Δ σ) (B : Ty) :
    SubRespects (B :: Γ) (B :: Δ) (liftSub σ) := by
  intro i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    exact HasType.var (Lookup.zero Δ B)
  | succ i => exact weaken_typing (hσ hi) B

end SubRespects

theorem subst_typing {Γ Δ : Ctx} {σ : Sub} {t : Raw} {A : Ty}
    (hσ : SubRespects Γ Δ σ) (ht : HasType Γ t A) :
    HasType Δ (subst σ t) A := by
  induction ht generalizing Δ σ with
  | var hi => exact hσ hi
  | lam ht ih => exact HasType.lam (ih (hσ.lift _))
  | app hf hu ihf ihu => exact HasType.app (ihf hσ) (ihu hσ)

theorem subst_scoped {n m : Nat} {σ : Sub} {t : Raw}
    (ht : Scoped n t) (hσ : ∀ i, i < n → Scoped m (σ i)) :
    Scoped m (subst σ t) := by
  induction t generalizing n m σ with
  | var i => exact hσ i ht
  | lam A t ih =>
    apply ih ht
    intro i hi
    cases i with
    | zero => exact Nat.zero_lt_succ m
    | succ i =>
      exact rename_scoped (hσ i (Nat.lt_of_succ_lt_succ hi))
        (by intro j hj; exact Nat.succ_lt_succ hj)
  | app f u ihf ihu => exact ⟨ihf ht.1 hσ, ihu ht.2 hσ⟩

theorem liftSub_renSub (ρ : Ren) :
    liftSub (renSub ρ) = renSub (liftRen ρ) := by
  funext i
  cases i <;> rfl

theorem renSub_respects {Γ Δ : Ctx} {ρ : Ren} (hρ : RenRespects Γ Δ ρ) :
    SubRespects Γ Δ (renSub ρ) := by
  intro i A hi
  exact HasType.var (hρ hi)

theorem idSub_respects (Γ : Ctx) : SubRespects Γ Γ idSub := by
  intro i A hi
  exact HasType.var hi

theorem subst_renSub (ρ : Ren) (t : Raw) :
    subst (renSub ρ) t = rename ρ t := by
  induction t generalizing ρ with
  | var i => rfl
  | lam A t ih => simp only [subst, rename, liftSub_renSub, ih]
  | app f u ihf ihu => simp only [subst, rename, ihf, ihu]

theorem subst_id (t : Raw) : subst idSub t = t := by
  change subst (renSub id) t = t
  rw [subst_renSub, rename_id]

theorem liftSub_precomp (σ : Sub) (ρ : Ren) :
    liftSub (σ ∘ ρ) = liftSub σ ∘ liftRen ρ := by
  funext i
  cases i <;> rfl

theorem subst_rename (σ : Sub) (ρ : Ren) (t : Raw) :
    subst σ (rename ρ t) = subst (σ ∘ ρ) t := by
  induction t generalizing σ ρ with
  | var i => rfl
  | lam A t ih => simp only [subst, rename, ih, liftSub_precomp]
  | app f u ihf ihu => simp only [subst, rename, ihf, ihu]

theorem rename_lift_weaken (ρ : Ren) (t : Raw) :
    rename (liftRen ρ) (weaken t) = weaken (rename ρ t) := by
  unfold weaken
  rw [rename_comp, rename_comp]
  rfl

theorem liftSub_map_rename (ρ : Ren) (σ : Sub) :
    liftSub (fun i => rename ρ (σ i)) = fun i => rename (liftRen ρ) (liftSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (rename_lift_weaken ρ (σ i)).symm

theorem rename_subst (ρ : Ren) (σ : Sub) (t : Raw) :
    rename ρ (subst σ t) = subst (fun i => rename ρ (σ i)) t := by
  induction t generalizing ρ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, rename, ih, liftSub_map_rename]
  | app f u ihf ihu => simp only [subst, rename, ihf, ihu]

theorem subst_lift_weaken (σ : Sub) (t : Raw) :
    subst (liftSub σ) (weaken t) = weaken (subst σ t) := by
  unfold weaken
  rw [subst_rename, rename_subst]
  rfl

theorem liftSub_comp (τ σ : Sub) :
    liftSub (compSub τ σ) = compSub (liftSub τ) (liftSub σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (subst_lift_weaken τ (σ i)).symm

theorem subst_comp (τ σ : Sub) (t : Raw) :
    subst τ (subst σ t) = subst (compSub τ σ) t := by
  induction t generalizing τ σ with
  | var i => rfl
  | lam A t ih => simp only [subst, ih, liftSub_comp]
  | app f u ihf ihu => simp only [subst, ihf, ihu]

namespace SubRespects

theorem comp {Γ Δ Θ : Ctx} {σ τ : Sub}
    (hτ : SubRespects Δ Θ τ) (hσ : SubRespects Γ Δ σ) :
    SubRespects Γ Θ (compSub τ σ) := by
  intro i A hi
  exact subst_typing hτ (hσ hi)

end SubRespects

theorem compSub_id_left (σ : Sub) : compSub idSub σ = σ := by
  funext i
  exact subst_id (σ i)

theorem compSub_id_right (σ : Sub) : compSub σ idSub = σ := by
  rfl

theorem compSub_assoc (υ τ σ : Sub) :
    compSub (compSub υ τ) σ = compSub υ (compSub τ σ) := by
  funext i
  exact (subst_comp υ τ (σ i)).symm

theorem singleSub_respects {Γ : Ctx} {u : Raw} {A : Ty} (hu : HasType Γ u A) :
    SubRespects (A :: Γ) Γ (singleSub u) := by
  intro i B hi
  cases i with
  | zero =>
    have hAB : A = B := Option.some.inj hi
    subst B
    exact hu
  | succ i => exact HasType.var hi

theorem subst0_typing {Γ : Ctx} {t u : Raw} {A B : Ty}
    (ht : HasType (A :: Γ) t B) (hu : HasType Γ u A) :
    HasType Γ (subst0 t u) B := by
  exact subst_typing (singleSub_respects hu) ht

theorem subst0_scoped {n : Nat} {t u : Raw}
    (ht : Scoped (n + 1) t) (hu : Scoped n u) : Scoped n (subst0 t u) := by
  apply subst_scoped ht
  intro i hi
  cases i with
  | zero => exact hu
  | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem subst0_closed {t u : Raw} (ht : Scoped 1 t) (hu : Closed u) :
    Closed (subst0 t u) := by
  exact subst0_scoped ht hu

theorem subst0_weaken (t u : Raw) : subst0 (weaken t) u = t := by
  unfold subst0 weaken
  rw [subst_rename]
  change subst idSub t = t
  exact subst_id t

end Lemmatheca.TypeTheory.STLC
