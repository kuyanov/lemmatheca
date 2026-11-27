import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Reduction

/-! Parallel reduction on the existing annotated raw terms. -/
namespace Lemmatheca.TypeTheory.STLC

inductive Parallel : Raw → Raw → Prop where
  | var (i : Nat) : Parallel (.var i) (.var i)
  | lam (A : Ty) {b b' : Raw} : Parallel b b' → Parallel (.lam A b) (.lam A b')
  | app {f f' u u' : Raw} :
      Parallel f f' → Parallel u u' → Parallel (.app f u) (.app f' u')
  | beta (A : Ty) {b b' u u' : Raw} :
      Parallel b b' → Parallel u u' →
      Parallel (.app (.lam A b) u) (subst0 b' u')

abbrev ParallelSteps : Raw → Raw → Prop := Relation.ReflTransGen Parallel

def ParallelSub (σ τ : Sub) : Prop := ∀ i, Parallel (σ i) (τ i)

theorem Parallel.refl (t : Raw) : Parallel t t := by
  induction t with
  | var i => exact Parallel.var i
  | lam A b ih => exact Parallel.lam A ih
  | app f u ihf ihu => exact Parallel.app ihf ihu

theorem Beta.to_parallel {s t : Raw} (h : Beta s t) : Parallel s t := by
  induction h with
  | beta A b u => exact Parallel.beta A (Parallel.refl b) (Parallel.refl u)
  | lam A h ih => exact Parallel.lam A ih
  | appLeft u h ih => exact Parallel.app ih (Parallel.refl u)
  | appRight f h ih => exact Parallel.app (Parallel.refl f) ih

theorem Parallel.to_betaSteps {s t : Raw} (h : Parallel s t) : BetaSteps s t := by
  induction h with
  | var i => exact .refl
  | @lam A b b' h ih =>
    exact Relation.ReflTransGen.lift (Raw.lam A) (fun _ _ e => Beta.lam A e) b b' ih
  | @app f f' u u' hf hu ihf ihu =>
    have h₁ : BetaSteps (.app f u) (.app f' u) :=
      Relation.ReflTransGen.lift (fun x => Raw.app x u)
        (fun _ _ e => Beta.appLeft u e) f f' ihf
    have h₂ : BetaSteps (.app f' u) (.app f' u') :=
      Relation.ReflTransGen.lift (Raw.app f')
        (fun _ _ e => Beta.appRight f' e) u u' ihu
    exact h₁.trans h₂
  | @beta A b b' u u' hb hu ihb ihu =>
    have h₁ : BetaSteps (.lam A b) (.lam A b') :=
      Relation.ReflTransGen.lift (Raw.lam A) (fun _ _ e => Beta.lam A e) b b' ihb
    have h₂ : BetaSteps (.app (.lam A b) u) (.app (.lam A b') u) :=
      Relation.ReflTransGen.lift (fun x => Raw.app x u)
        (fun _ _ e => Beta.appLeft u e) _ _ h₁
    have h₃ : BetaSteps (.app (.lam A b') u) (.app (.lam A b') u') :=
      Relation.ReflTransGen.lift (Raw.app (.lam A b'))
        (fun _ _ e => Beta.appRight (.lam A b') e) u u' ihu
    exact (h₂.trans h₃).tail (Beta.beta A b' u')

theorem parallelSteps_iff_betaSteps (s t : Raw) :
    ParallelSteps s t ↔ BetaSteps s t := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail h step ih => exact ih.trans step.to_betaSteps
  · intro h
    induction h with
    | refl => exact .refl
    | tail h step ih => exact ih.tail step.to_parallel

theorem rename_subst0 (ρ : Ren) (b u : Raw) :
    rename ρ (subst0 b u) = subst0 (rename (liftRen ρ) b) (rename ρ u) := by
  unfold subst0
  rw [rename_subst, subst_rename]
  congr 1
  funext i
  cases i <;> rfl

theorem subst_subst0 (σ : Sub) (b u : Raw) :
    subst σ (subst0 b u) = subst0 (subst (liftSub σ) b) (subst σ u) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change σ i = subst (singleSub (subst σ u)) (weaken (σ i))
    exact (subst0_weaken (σ i) (subst σ u)).symm

theorem Parallel.rename {s t : Raw} (h : Parallel s t) (ρ : Ren) :
    Parallel (STLC.rename ρ s) (STLC.rename ρ t) := by
  induction h generalizing ρ with
  | var i => exact Parallel.var (ρ i)
  | lam A h ih => exact Parallel.lam A (ih (liftRen ρ))
  | app hf hu ihf ihu => exact Parallel.app (ihf ρ) (ihu ρ)
  | beta A hb hu ihb ihu =>
    simpa only [STLC.rename, rename_subst0] using
      Parallel.beta A (ihb (liftRen ρ)) (ihu ρ)

theorem ParallelSub.refl (σ : Sub) : ParallelSub σ σ := by
  intro i
  exact Parallel.refl (σ i)

theorem ParallelSub.lift {σ τ : Sub} (h : ParallelSub σ τ) :
    ParallelSub (liftSub σ) (liftSub τ) := by
  intro i
  cases i with
  | zero => exact Parallel.var 0
  | succ i => exact (h i).rename Nat.succ

theorem Parallel.subst {s t : Raw} (h : Parallel s t) {σ τ : Sub}
    (hστ : ParallelSub σ τ) : Parallel (STLC.subst σ s) (STLC.subst τ t) := by
  induction h generalizing σ τ with
  | var i => exact hστ i
  | lam A h ih => exact Parallel.lam A (ih hστ.lift)
  | app hf hu ihf ihu => exact Parallel.app (ihf hστ) (ihu hστ)
  | beta A hb hu ihb ihu =>
    simpa only [STLC.subst, subst_subst0] using
      Parallel.beta A (ihb hστ.lift) (ihu hστ)

theorem ParallelSub.single {u u' : Raw} (h : Parallel u u') :
    ParallelSub (singleSub u) (singleSub u') := by
  intro i
  cases i with
  | zero => exact h
  | succ i => exact Parallel.var i

theorem Parallel.opening {b b' u u' : Raw}
    (hb : Parallel b b') (hu : Parallel u u') :
    Parallel (subst0 b u) (subst0 b' u') := by
  exact hb.subst (ParallelSub.single hu)

theorem Parallel.var_iff (i : Nat) (t : Raw) :
    Parallel (.var i) t ↔ t = .var i := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact Parallel.var i

theorem ParallelSub.of_transport {σ τ : Sub}
    (h : ∀ s t, Parallel s t → Parallel (subst σ s) (subst τ t)) :
    ParallelSub σ τ := by
  intro i
  exact h _ _ (Parallel.var i)

end Lemmatheca.TypeTheory.STLC
