import Lemmatheca.LogicalReducibilityForCallByValueSimplyTypedLambdaTerms.Reducibility

namespace Lemmatheca.TypeTheory.STLC

/-- Fill the new head and retain the old substitution at successor positions. -/
def headSub (v : Raw) (σ : Sub) : Sub
  | 0 => v
  | i + 1 => σ i

theorem subst_lift_open (σ : Sub) (b v : Raw) :
    subst0 (subst (liftSub σ) b) v = subst (headSub v σ) b := by
  unfold subst0
  rw [subst_comp]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact subst0_weaken (σ i) v

namespace CBV

/-- Requirements are restricted to the actual positions and types of the context. -/
def Closing (Γ : Ctx) (σ : Sub) : Prop :=
  ∀ {i A}, Lookup Γ i A → Value (σ i) ∧ Reducible A (σ i)

theorem Closing.respects {Γ : Ctx} {σ : Sub} (hσ : Closing Γ σ) :
    SubRespects Γ [] σ := by
  intro i A hi
  exact (hσ hi).2.typing

theorem Closing.empty (σ : Sub) : Closing [] σ := by
  intro i A hi
  exact (Lookup.nil i A hi).elim

theorem Closing.extend {Γ : Ctx} {σ : Sub} {A : Ty} {v : Raw}
    (hσ : Closing Γ σ) (hv : Value v) (hr : Reducible A v) :
    Closing (A :: Γ) (headSub v σ) := by
  intro i B hi
  cases i with
  | zero =>
    have hAB : A = B := Option.some.inj hi
    subst B
    exact ⟨hv, hr⟩
  | succ i => exact hσ hi

theorem reducible_close_lam {Γ : Ctx} {σ : Sub} {A B : Ty} {b : Raw}
    (hb : HasType (A :: Γ) b B) (hσ : Closing Γ σ)
    (ih : ∀ τ, Closing (A :: Γ) τ → Reducible B (subst τ b)) :
    Reducible (.arrow A B) (.lam A (subst (liftSub σ) b)) := by
  let c := subst (liftSub σ) b
  have hc : HasType [A] c B := subst_typing (SubRespects.lift (Closing.respects hσ) A) hb
  have hL : Value (.lam A c) := Value.lam A c
  refine ⟨HasType.lam hc, hL.halts, ?_⟩
  intro a ha
  obtain ⟨v, hav, hv, hRv⟩ := ha.returns
  have hcv : Reducible B (subst0 c v) := by
    change Reducible B (subst0 (subst (liftSub σ) b) v)
    rw [subst_lift_open]
    exact ih (headSub v σ) (hσ.extend hv hRv)
  have hlast := value_beta_expansion hc hv hRv hcv
  have htrace : Steps (.app (.lam A c) a) (.app (.lam A c) v) :=
    Relation.ReflTransGen.lift (Raw.app (.lam A c))
      (fun _ _ step => Step.appRight (.lam A c) hL step) a v hav
  exact (reducible_steps B htrace).2 (HasType.app (HasType.lam hc) ha.typing) hlast

theorem fundamental {Γ : Ctx} {t : Raw} {A : Ty}
    (ht : HasType Γ t A) (σ : Sub) (hσ : Closing Γ σ) :
    Reducible A (subst σ t) := by
  induction ht generalizing σ with
  | var hi => exact (hσ hi).2
  | lam hb ih => exact reducible_close_lam hb hσ ih
  | app hf ha ihf iha => exact (ihf σ hσ).app (iha σ hσ)

theorem closed_typed_reducible {t : Raw} {A : Ty} (ht : HasType [] t A) :
    Reducible A t := by
  have h := fundamental ht idSub (Closing.empty idSub)
  simpa only [subst_id] using h

theorem no_closed_atom (i : Nat) (t : Raw) : ¬ HasType [] t (.atom i) := by
  intro ht
  exact not_reducible_atom i t (closed_typed_reducible ht)

end CBV
end Lemmatheca.TypeTheory.STLC
