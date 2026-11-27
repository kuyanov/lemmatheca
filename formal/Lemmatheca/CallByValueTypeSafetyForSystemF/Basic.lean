import Lemmatheca.BetaReductionAndTypePreservationInSystemF.Basic

/-! Weak left-to-right System F evaluation stops at either kind of abstraction. -/
namespace Lemmatheca.TypeTheory.SystemF.CBV

inductive Value : Raw → Prop where
  | lam (A : Ty) (t : Raw) : Value (.lam A t)
  | typeLam (t : Raw) : Value (.typeLam t)

inductive Step : Raw → Raw → Prop where
  | appL {f f' a : Raw} : Step f f' → Step (.app f a) (.app f' a)
  | appR {f a a' : Raw} : Value f → Step a a' → Step (.app f a) (.app f a')
  | termBeta {A : Ty} {t a : Raw} :
      Value a → Step (.app (.lam A t) a) (Raw.subst0 t a)
  | typeApp {t t' : Raw} {U : Ty} :
      Step t t' → Step (.typeApp t U) (.typeApp t' U)
  | typeBeta {t : Raw} {U : Ty} :
      Step (.typeApp (.typeLam t) U) (Raw.typeSubst0 t U)

def Normal (t : Raw) : Prop := ∀ u, ¬ Step t u

def Stuck (t : Raw) : Prop := Normal t ∧ ¬ Value t

theorem Value.no_step {v : Raw} (hv : Value v) : Normal v := by
  cases hv <;> intro u h <;> cases h

theorem Step.to_beta {s t : Raw} (h : Step s t) : Beta s t := by
  induction h with
  | appL _ ih => exact Beta.appL ih
  | appR _ _ ih => exact Beta.appR ih
  | termBeta _ => exact Beta.termBeta
  | typeApp _ ih => exact Beta.typeApp ih
  | typeBeta => exact Beta.typeBeta

theorem Step.deterministic {s t u : Raw} (ht : Step s t) (hu : Step s u) :
    t = u := by
  induction ht generalizing u with
  | appL h ih =>
    cases hu with
    | appL h' => exact congrArg (fun f => Raw.app f _) (ih h')
    | appR hvf _ => exact (hvf.no_step _ h).elim
    | termBeta _ => exact ((Value.lam _ _).no_step _ h).elim
  | appR hvf h ih =>
    cases hu with
    | appL h' => exact (hvf.no_step _ h').elim
    | appR _ h' => exact congrArg (Raw.app _) (ih h')
    | termBeta hva => exact (hva.no_step _ h).elim
  | termBeta hva =>
    cases hu with
    | appL h' => exact ((Value.lam _ _).no_step _ h').elim
    | appR _ h' => exact (hva.no_step _ h').elim
    | termBeta _ => rfl
  | typeApp h ih =>
    cases hu with
    | typeApp h' => exact congrArg (fun t => Raw.typeApp t _) (ih h')
    | typeBeta => exact ((Value.typeLam _).no_step _ h).elim
  | typeBeta =>
    cases hu with
    | typeApp h' => exact ((Value.typeLam _).no_step _ h').elim
    | typeBeta => rfl

theorem canonical_arrow {n : Nat} {Γ : Ctx} {v : Raw} {A B : Ty}
    (hv : Value v) (ht : HasType n Γ v (.arr A B)) :
    ∃ t, v = .lam A t ∧ Scoped n A ∧ HasType n (A :: Γ) t B := by
  cases hv with
  | lam C t =>
    cases ht with
    | lam hA hb => exact ⟨t, rfl, hA, hb⟩
  | typeLam t => cases ht

theorem canonical_all {n : Nat} {Γ : Ctx} {v : Raw} {A : Ty}
    (hv : Value v) (ht : HasType n Γ v (.all A)) :
    ∃ t, v = .typeLam t ∧ HasType (n + 1) (Γ.map Ty.weaken) t A := by
  cases hv with
  | lam C t => cases ht
  | typeLam t =>
    cases ht with
    | typeLam hb => exact ⟨t, rfl, hb⟩

theorem no_value_var {n : Nat} {Γ : Ctx} {v : Raw} {i : Nat}
    (hv : Value v) : ¬ HasType n Γ v (.var i) := by
  intro ht
  cases hv <;> cases ht

/-- Only the term context is empty; the available type prefix is arbitrary. -/
theorem progress {n : Nat} {t : Raw} {A : Ty} (ht : HasType n [] t A) :
    Value t ∨ ∃ u, Step t u := by
  induction t generalizing n A with
  | var i =>
    cases ht with
    | var _ hi => cases hi
  | lam D t _ => exact Or.inl (Value.lam D t)
  | typeLam t _ => exact Or.inl (Value.typeLam t)
  | app f a ihf iha =>
    cases ht with
    | app hf ha =>
      rcases ihf hf with hvf | ⟨f', hstep⟩
      · rcases iha ha with hva | ⟨a', hstep⟩
        · obtain ⟨body, rfl, _, _⟩ := canonical_arrow hvf hf
          exact Or.inr ⟨_, Step.termBeta hva⟩
        · exact Or.inr ⟨_, Step.appR hvf hstep⟩
      · exact Or.inr ⟨_, Step.appL hstep⟩
  | typeApp f U ih =>
    cases ht with
    | typeApp hf _ =>
      rcases ih hf with hvf | ⟨f', hstep⟩
      · obtain ⟨body, rfl, _⟩ := canonical_all hvf hf
        exact Or.inr ⟨_, Step.typeBeta⟩
      · exact Or.inr ⟨_, Step.typeApp hstep⟩

theorem normal_iff_value {n : Nat} {t : Raw} {A : Ty} (ht : HasType n [] t A) :
    Normal t ↔ Value t := by
  constructor
  · intro hn
    rcases progress ht with hv | ⟨u, hu⟩
    · exact hv
    · exact (hn u hu).elim
  · exact Value.no_step

/-- The finite relation is the native closure, without a second path datatype. -/
theorem finite_type_safety {n : Nat} {s t : Raw} {A : Ty}
    (hs : HasType n [] s A) (h : Relation.ReflTransGen Step s t) :
    HasType n [] t A ∧ ¬ Stuck t ∧ (Normal t → Value t) := by
  have hβ : Relation.ReflTransGen Beta s t :=
    Relation.ReflTransGen.mono (fun _ _ hst => hst.to_beta) _ _ h
  have ht := Beta.preserves_type_star hβ hs
  have hnv := (normal_iff_value ht).mp
  exact ⟨ht, fun hstuck => hstuck.2 (hnv hstuck.1), hnv⟩

theorem unique_returned_values {s v w : Raw}
    (hv : Relation.ReflTransGen Step s v) (hw : Relation.ReflTransGen Step s w)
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

end Lemmatheca.TypeTheory.SystemF.CBV
