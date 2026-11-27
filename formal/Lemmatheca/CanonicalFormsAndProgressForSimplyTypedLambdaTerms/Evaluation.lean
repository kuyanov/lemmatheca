import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Reduction

/-! Weak left-to-right call-by-value evaluation on the existing raw pure-arrow STLC. -/
namespace Lemmatheca.TypeTheory.STLC.CBV

inductive Value : Raw → Prop where
  | lam (A : Ty) (body : Raw) : Value (.lam A body)

inductive Step : Raw → Raw → Prop where
  | appLeft (arg : Raw) {f f' : Raw} :
      Step f f' → Step (.app f arg) (.app f' arg)
  | appRight (f : Raw) {arg arg' : Raw} :
      Value f → Step arg arg' → Step (.app f arg) (.app f arg')
  | beta (A : Ty) (body arg : Raw) :
      Value arg → Step (.app (.lam A body) arg) (subst0 body arg)

def Normal (t : Raw) : Prop := ∀ u, ¬ Step t u

def Stuck (t : Raw) : Prop := Normal t ∧ ¬ Value t

abbrev Steps : Raw → Raw → Prop := Relation.ReflTransGen Step

theorem Value.no_step {v : Raw} (hv : Value v) : Normal v := by
  cases hv
  intro u h
  cases h

theorem Step.to_beta {s t : Raw} (h : Step s t) : Beta s t := by
  induction h with
  | appLeft arg h ih => exact Beta.appLeft arg ih
  | appRight f hv h ih => exact Beta.appRight f ih
  | beta A body arg hv => exact Beta.beta A body arg

theorem canonical_arrow {Γ : Ctx} {v : Raw} {A B : Ty}
    (hv : Value v) (ht : HasType Γ v (.arrow A B)) :
    ∃ body, v = .lam A body ∧ HasType (A :: Γ) body B := by
  cases hv with
  | lam C body =>
    cases ht with
    | lam hb => exact ⟨body, rfl, hb⟩

theorem no_value_atom {Γ : Ctx} {v : Raw} {i : Nat} (hv : Value v) :
    ¬ HasType Γ v (.atom i) := by
  cases hv
  intro ht
  cases ht

theorem progress_closed {t : Raw} (ht : Closed t) :
    Value t ∨ ∃ u, Step t u := by
  induction t with
  | var i => simp [Closed, Scoped] at ht
  | lam A body ih => exact Or.inl (.lam A body)
  | app f arg ihf iha =>
    rcases ihf ht.1 with hvf | ⟨f', hf⟩
    · rcases iha ht.2 with hva | ⟨arg', ha⟩
      · cases hvf with
        | lam A body => exact Or.inr ⟨_, Step.beta A body arg hva⟩
      · exact Or.inr ⟨_, Step.appRight f hvf ha⟩
    · exact Or.inr ⟨_, Step.appLeft arg hf⟩

theorem progress_typed {t : Raw} {A : Ty} (ht : HasType [] t A) :
    Value t ∨ ∃ u, Step t u := by
  induction t generalizing A with
  | var i =>
    cases ht with
    | var h => exact (Lookup.nil i A h).elim
  | lam D body ih => exact Or.inl (.lam D body)
  | app f arg ihf iha =>
    cases ht with
    | app hf ha =>
      rcases ihf hf with hvf | ⟨f', hstep⟩
      · rcases iha ha with hva | ⟨arg', hstep⟩
        · obtain ⟨body, rfl, _⟩ := canonical_arrow hvf hf
          exact Or.inr ⟨_, Step.beta _ body arg hva⟩
        · exact Or.inr ⟨_, Step.appRight f hvf hstep⟩
      · exact Or.inr ⟨_, Step.appLeft arg hstep⟩

theorem normal_iff_value_of_closed {t : Raw} (ht : Closed t) :
    Normal t ↔ Value t := by
  constructor
  · intro hn
    rcases progress_closed ht with hv | ⟨u, hu⟩
    · exact hv
    · exact (hn u hu).elim
  · exact Value.no_step

theorem not_stuck_of_closed {t : Raw} (ht : Closed t) : ¬ Stuck t := by
  rintro ⟨hn, hnv⟩
  exact hnv ((normal_iff_value_of_closed ht).mp hn)

theorem Steps.to_beta {s t : Raw} (h : Steps s t) : BetaSteps s t := by
  induction h with
  | refl => exact .refl
  | tail hstep step ih => exact ih.tail step.to_beta

theorem finite_type_safety {s t : Raw} {A : Ty}
    (hs : HasType [] s A) (h : Steps s t) :
    HasType [] t A ∧ ¬ Stuck t ∧ (Normal t → Value t) := by
  have ht := h.to_beta.preserve_type hs
  exact ⟨ht, not_stuck_of_closed ht.closed,
    (normal_iff_value_of_closed ht.closed).mp⟩

theorem Step.deterministic {s t u : Raw} (ht : Step s t) (hu : Step s u) :
    t = u := by
  induction ht generalizing u with
  | appLeft arg h ih =>
    cases hu with
    | appLeft arg h' => exact congrArg (fun f => Raw.app f arg) (ih h')
    | appRight f hvf harg => exact (hvf.no_step _ h).elim
    | beta A body arg hvarg => exact ((Value.lam A body).no_step _ h).elim
  | appRight f hvf h ih =>
    cases hu with
    | appLeft arg h' => exact (hvf.no_step _ h').elim
    | appRight f hvf' h' => exact congrArg (Raw.app f) (ih h')
    | beta A body arg hvarg => exact (hvarg.no_step _ h).elim
  | beta A body arg hvarg =>
    cases hu with
    | appLeft arg h' => exact ((Value.lam A body).no_step _ h').elim
    | appRight f hvf h' => exact (hvarg.no_step _ h').elim
    | beta A body arg hvarg' => rfl

theorem Steps.unique_values {s v w : Raw} (hv : Steps s v) (hw : Steps s w)
    (hvv : Value v) (hwv : Value w) : v = w := by
  induction hv using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl =>
    rcases hw.cases_head with heq | ⟨u, hu, _⟩
    · exact heq
    · exact (hvv.no_step _ hu).elim
  | @head s u hsu huv ih =>
    rcases hw.cases_head with heq | ⟨u', hsu', hu'w⟩
    · subst w
      exact (hwv.no_step _ hsu).elim
    · have heq := hsu.deterministic hsu'
      subst u'
      exact ih hu'w hwv

end Lemmatheca.TypeTheory.STLC.CBV
