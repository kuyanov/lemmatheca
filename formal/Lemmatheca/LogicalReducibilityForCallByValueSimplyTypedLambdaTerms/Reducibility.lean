import Lemmatheca.CanonicalFormsAndProgressForSimplyTypedLambdaTerms.Evaluation

/-! Type-recursive reducibility for the existing weak call-by-value STLC. -/
namespace Lemmatheca.TypeTheory.STLC.CBV

/-- An actual finite weak evaluation to an abstraction value. -/
def Halts (t : Raw) : Prop := ∃ v, Steps t v ∧ Value v

/-- Closed typed halting, with the arrow clause testing every reducible input. -/
def Reducible : Ty → Raw → Prop
  | .atom i, t => HasType [] t (.atom i) ∧ Halts t
  | .arrow A B, t => HasType [] t (.arrow A B) ∧ Halts t ∧
      ∀ a, Reducible A a → Reducible B (.app t a)

theorem Value.halts {v : Raw} (hv : Value v) : Halts v := by
  exact ⟨v, .refl, hv⟩

theorem Step.halts_iff {t u : Raw} (h : Step t u) : Halts t ↔ Halts u := by
  constructor
  · rintro ⟨v, htv, hv⟩
    rcases htv.cases_head with heq | ⟨u', htu', hu'v⟩
    · subst v
      exact (hv.no_step _ h).elim
    · have heq := h.deterministic htu'
      subst u'
      exact ⟨v, hu'v, hv⟩
  · rintro ⟨v, huv, hv⟩
    exact ⟨v, huv.head h, hv⟩

theorem Reducible.typing {A : Ty} {t : Raw} (h : Reducible A t) : HasType [] t A := by
  cases A <;> exact h.1

theorem Reducible.halts {A : Ty} {t : Raw} (h : Reducible A t) : Halts t := by
  cases A with
  | atom i => exact h.2
  | arrow A B => exact h.2.1

theorem Reducible.app {A B : Ty} {f a : Raw}
    (hf : Reducible (.arrow A B) f) (ha : Reducible A a) : Reducible B (.app f a) := by
  exact hf.2.2 a ha

theorem not_reducible_atom (i : Nat) (t : Raw) : ¬ Reducible (.atom i) t := by
  rintro ⟨ht, v, htv, hv⟩
  exact no_value_atom hv (htv.to_beta.preserve_type ht)

/-- Both directions are kept together for the induction on the type code. -/
theorem reducible_step (C : Ty) {t u : Raw} (h : Step t u) :
    (Reducible C t → Reducible C u) ∧
    (HasType [] t C → Reducible C u → Reducible C t) := by
  induction C generalizing t u with
  | atom i =>
    constructor
    · intro ht
      exact ⟨h.to_beta.preserve_type ht.1, h.halts_iff.mp ht.2⟩
    · intro ht hu
      exact ⟨ht, h.halts_iff.mpr hu.2⟩
  | arrow A B _ ihB =>
    constructor
    · intro ht
      refine ⟨h.to_beta.preserve_type ht.1, h.halts_iff.mp ht.2.1, ?_⟩
      intro a ha
      exact (ihB (Step.appLeft a h)).1 (ht.2.2 a ha)
    · intro ht hu
      refine ⟨ht, h.halts_iff.mpr hu.2.1, ?_⟩
      intro a ha
      exact (ihB (Step.appLeft a h)).2 (.app ht ha.typing) (hu.2.2 a ha)

theorem reducible_steps (C : Ty) {t u : Raw} (h : Steps t u) :
    (Reducible C t → Reducible C u) ∧
    (HasType [] t C → Reducible C u → Reducible C t) := by
  induction h with
  | refl => exact ⟨id, fun _ => id⟩
  | tail h step ih =>
    constructor
    · intro ht
      exact (reducible_step C step).1 (ih.1 ht)
    · intro ht hu
      exact ih.2 ht ((reducible_step C step).2 ((Steps.to_beta h).preserve_type ht) hu)

theorem Reducible.returns {A : Ty} {t : Raw} (h : Reducible A t) :
    ∃ v, Steps t v ∧ Value v ∧ Reducible A v := by
  obtain ⟨v, htv, hv⟩ := h.halts
  exact ⟨v, htv, hv, (reducible_steps A htv).1 h⟩

theorem value_beta_expansion {A B : Ty} {b v : Raw}
    (hb : HasType [A] b B) (hv : Value v) (hr : Reducible A v)
    (hbody : Reducible B (subst0 b v)) :
    Reducible B (.app (.lam A b) v) := by
  exact (reducible_step B (Step.beta A b v hv)).2
    (.app (.lam hb) hr.typing) hbody

theorem application_returns {A B : Ty} {f a : Raw}
    (hf : Reducible (.arrow A B) f) (ha : Reducible A a) :
    ∃ v w z, Steps f v ∧ Value v ∧ Steps a w ∧ Value w ∧
      Steps (.app v w) z ∧ Value z ∧ Reducible B z ∧
      Steps (.app f a) (.app v a) ∧ Steps (.app v a) (.app v w) ∧
      Steps (.app f a) z := by
  obtain ⟨v, hfv, hv, hRv⟩ := hf.returns
  obtain ⟨w, haw, hw, hRw⟩ := ha.returns
  obtain ⟨z, hvwz, hz, hRz⟩ := (hRv.app hRw).returns
  have hleft : Steps (.app f a) (.app v a) :=
    Relation.ReflTransGen.lift (p := Step) (fun t => Raw.app t a)
      (fun _ _ h => Step.appLeft a h) _ _ hfv
  have hright : Steps (.app v a) (.app v w) :=
    Relation.ReflTransGen.lift (p := Step) (Raw.app v)
      (fun _ _ h => Step.appRight v hv h) _ _ haw
  exact ⟨v, w, z, hfv, hv, haw, hw, hvwz, hz, hRz,
    hleft, hright, (hleft.trans hright).trans hvwz⟩

end Lemmatheca.TypeTheory.STLC.CBV
