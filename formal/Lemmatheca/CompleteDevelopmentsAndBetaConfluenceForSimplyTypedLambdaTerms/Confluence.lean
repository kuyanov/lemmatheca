import Lemmatheca.ParallelBetaReductionForSimplyTypedLambdaTerms.Parallel

/-! Complete developments and confluence on the shared annotated raw syntax. -/
namespace Lemmatheca.TypeTheory.STLC

/-- Inspect source heads, developing each source redex without recurring on its contractum. -/
def completeDev : Raw → Raw
  | .var i => .var i
  | .lam A b => .lam A (completeDev b)
  | .app (.lam _ b) u => subst0 (completeDev b) (completeDev u)
  | .app f u => .app (completeDev f) (completeDev u)

theorem parallel_completeDev (t : Raw) : Parallel t (completeDev t) := by
  induction t with
  | var i => exact Parallel.var i
  | lam A b ih => exact Parallel.lam A ih
  | app f u ihf ihu =>
    cases f with
    | var i => exact Parallel.app ihf ihu
    | lam A b =>
      cases ihf with
      | lam A hb => exact Parallel.beta A hb ihu
    | app f v => exact Parallel.app ihf ihu

theorem Parallel.triangle {s t : Raw} (h : Parallel s t) :
    Parallel t (completeDev s) := by
  induction h with
  | var i => exact Parallel.var i
  | lam A h ih => exact Parallel.lam A ih
  | @app f f' u u' hf hu ihf ihu =>
    cases f with
    | var i => exact Parallel.app ihf ihu
    | lam A b =>
      cases hf with
      | lam A hb =>
        cases ihf with
        | lam A ihb => exact Parallel.beta A ihb ihu
    | app f v => exact Parallel.app ihf ihu
  | beta A hb hu ihb ihu => exact Parallel.opening ihb ihu

theorem Parallel.diamond {s u v : Raw} (hu : Parallel s u) (hv : Parallel s v) :
    ∃ w, Parallel u w ∧ Parallel v w := by
  exact ⟨completeDev s, hu.triangle, hv.triangle⟩

theorem parallel_strip {s u v : Raw} (hu : Parallel s u) (hv : ParallelSteps s v) :
    ∃ w, ParallelSteps u w ∧ Parallel v w := by
  induction hv using Relation.ReflTransGen.head_induction_on generalizing u with
  | refl => exact ⟨u, .refl, hu⟩
  | @head s c hsc hcv ih =>
    obtain ⟨d, hud, hcd⟩ := hu.diamond hsc
    obtain ⟨w, hdw, hvw⟩ := ih hcd
    exact ⟨w, hdw.head hud, hvw⟩

theorem parallel_confluent {s u v : Raw}
    (hu : ParallelSteps s u) (hv : ParallelSteps s v) :
    ∃ w, ParallelSteps u w ∧ ParallelSteps v w := by
  induction hu using Relation.ReflTransGen.head_induction_on generalizing v with
  | refl => exact ⟨v, hv, .refl⟩
  | @head s a hsa hau ih =>
    obtain ⟨d, had, hvd⟩ := parallel_strip hsa hv
    obtain ⟨w, huw, hdw⟩ := ih had
    exact ⟨w, huw, hdw.head hvd⟩

theorem beta_confluent {s u v : Raw} (hu : BetaSteps s u) (hv : BetaSteps s v) :
    ∃ w, BetaSteps u w ∧ BetaSteps v w := by
  obtain ⟨w, huw, hvw⟩ := parallel_confluent
    ((parallelSteps_iff_betaSteps s u).mpr hu) ((parallelSteps_iff_betaSteps s v).mpr hv)
  exact ⟨w, (parallelSteps_iff_betaSteps u w).mp huw,
    (parallelSteps_iff_betaSteps v w).mp hvw⟩

/-- Native joinability specialized to finite forward reductions on the existing syntax. -/
abbrev BetaJoin : Raw → Raw → Prop := Relation.Join BetaSteps

theorem betaConv_iff_join (u v : Raw) : BetaConv u v ↔ BetaJoin u v := by
  constructor
  · intro h
    induction h with
    | rel u v h =>
      exact Relation.le_join_of_refl (r := BetaSteps) u v (.single h)
    | refl u => exact (Relation.Join.refl (r := BetaSteps)).refl u
    | symm u v h ih => exact (Relation.Join.symm (r := BetaSteps)).symm u v ih
    | trans u v w h₁ h₂ ih₁ ih₂ =>
      exact (Relation.isTrans_join (r := BetaSteps)
        (fun _ _ _ hu hv => beta_confluent hu hv)).trans u v w ih₁ ih₂
  · rintro ⟨w, huw, hvw⟩
    exact Relation.EqvGen.trans u w v
      (Relation.EqvGen.reflTransGen_le_eqvGen Beta u w huw)
      (Relation.EqvGen.symm v w (Relation.EqvGen.reflTransGen_le_eqvGen Beta v w hvw))

theorem BetaNormal.steps_eq {n t : Raw} (hn : BetaNormal n) (h : BetaSteps n t) :
    t = n := by
  rcases h.cases_head with heq | ⟨u, hu, _⟩
  · exact heq.symm
  · exact (hn u hu).elim

theorem beta_normal_unique {s n m : Raw}
    (hn : BetaSteps s n) (hm : BetaSteps s m)
    (hnn : BetaNormal n) (hmn : BetaNormal m) : n = m := by
  obtain ⟨w, hnw, hmw⟩ := beta_confluent hn hm
  exact (hnn.steps_eq hnw).symm.trans (hmn.steps_eq hmw)

theorem betaNormal_conv_iff_eq {n m : Raw} (hn : BetaNormal n) (hm : BetaNormal m) :
    BetaConv n m ↔ n = m := by
  constructor
  · intro h
    obtain ⟨w, hnw, hmw⟩ := (betaConv_iff_join n m).mp h
    exact (hn.steps_eq hnw).symm.trans (hm.steps_eq hmw)
  · rintro rfl
    exact Relation.EqvGen.refl n

theorem betaConv_normal_iff_steps {s n : Raw} (hn : BetaNormal n) :
    BetaConv s n ↔ BetaSteps s n := by
  constructor
  · intro h
    obtain ⟨w, hsw, hnw⟩ := (betaConv_iff_join s n).mp h
    exact (hn.steps_eq hnw) ▸ hsw
  · intro h
    exact Relation.EqvGen.reflTransGen_le_eqvGen Beta s n h

theorem typed_beta_join {Γ : Ctx} {T : Ty} {s u v : Raw}
    (hs : HasType Γ s T) (hu : BetaSteps s u) (hv : BetaSteps s v) :
    HasType Γ u T ∧ HasType Γ v T ∧
      ∃ w, BetaSteps u w ∧ BetaSteps v w ∧ HasType Γ w T := by
  have huT := hu.preserve_type hs
  have hvT := hv.preserve_type hs
  obtain ⟨w, huw, hvw⟩ := beta_confluent hu hv
  exact ⟨huT, hvT, w, huw, hvw, huw.preserve_type huT⟩

theorem typed_betaConv_join {Γ : Ctx} {T : Ty} {u v : Raw}
    (hu : HasType Γ u T) (h : BetaConv u v) :
    ∃ w, BetaSteps u w ∧ BetaSteps v w ∧ HasType Γ w T := by
  obtain ⟨w, huw, hvw⟩ := (betaConv_iff_join u v).mp h
  exact ⟨w, huw, hvw, huw.preserve_type hu⟩

end Lemmatheca.TypeTheory.STLC
