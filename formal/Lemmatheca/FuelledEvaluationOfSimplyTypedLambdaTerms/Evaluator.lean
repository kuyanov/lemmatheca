import Lemmatheca.TerminationOfCallByValueSimplyTypedLambdaEvaluation.Termination

namespace Lemmatheca.TypeTheory.STLC.CBV

/-- Inspect strict source subtrees and compute one guarded weak step. -/
def nextStep : Raw → Option Raw
  | .var _ => none
  | .lam _ _ => none
  | .app f a =>
      match f with
      | .lam _A b =>
          match a with
          | .lam _ _ => some (subst0 b a)
          | _ => (nextStep a).map (Raw.app f)
      | _ => (nextStep f).map (fun f' => Raw.app f' a)
termination_by structural t => t

inductive FuelResult where
  | done (value : Raw)
  | stuck (residual : Raw)
  | out (residual : Raw)
  deriving Repr

/-- Diagnose values and stuck terms before consulting the remaining step budget. -/
def evalFuel : Nat → Raw → FuelResult
  | n, t =>
      match t with
      | .lam _ _ => .done t
      | _ =>
          match nextStep t with
          | none => .stuck t
          | some u =>
              match n with
              | 0 => .out t
              | k + 1 => evalFuel k u
termination_by structural n _ => n

theorem next_iff_step (t u : Raw) : nextStep t = some u ↔ Step t u := by
  constructor
  · intro h
    induction t generalizing u with
    | var i => simp [nextStep] at h
    | lam A body ih => simp [nextStep] at h
    | app f a ihf iha =>
      cases f with
      | var i => simp [nextStep] at h
      | lam A body =>
        cases a with
        | var i => simp [nextStep] at h
        | lam B b =>
          have heq : subst0 body (.lam B b) = u := Option.some.inj h
          subst u
          exact Step.beta A body (.lam B b) (.lam B b)
        | app a₁ a₂ =>
          change (nextStep (.app a₁ a₂)).map (Raw.app (.lam A body)) = some u at h
          obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp h
          exact Step.appRight _ (.lam A body) (iha a' ha')
      | app f₁ f₂ =>
        change (nextStep (.app f₁ f₂)).map (fun f' => Raw.app f' a) = some u at h
        obtain ⟨f', hf', rfl⟩ := Option.map_eq_some_iff.mp h
        exact Step.appLeft a (ihf f' hf')
  · intro h
    induction h with
    | @appLeft arg f f' h ih =>
      cases f with
      | var i => cases h
      | lam A body => cases h
      | app f₁ f₂ =>
        change (nextStep (.app f₁ f₂)).map (fun g => Raw.app g arg) = some _
        rw [ih]
        rfl
    | @appRight f arg arg' hv h ih =>
      cases hv with
      | lam A body =>
        cases arg with
        | var i => cases h
        | lam B b => cases h
        | app a₁ a₂ =>
          change (nextStep (.app a₁ a₂)).map (Raw.app (.lam A body)) = some _
          rw [ih]
          rfl
    | beta A body arg hv =>
      cases hv
      rfl

theorem next_none_iff_normal (t : Raw) : nextStep t = none ↔ Normal t := by
  constructor
  · intro hn u hu
    have hs := (next_iff_step t u).mpr hu
    rw [hn] at hs
    cases hs
  · intro hn
    cases hs : nextStep t with
    | none => rfl
    | some u => exact (hn u ((next_iff_step t u).mp hs)).elim

theorem evalFuel_sound (n : Nat) (t : Raw) :
    (∀ v, evalFuel n t = .done v → Steps t v ∧ Value v) ∧
    (∀ u, evalFuel n t = .stuck u → Steps t u ∧ Normal u ∧ ¬ Value u) ∧
    (∀ u, evalFuel n t = .out u → Steps t u ∧ ¬ Value u ∧ ∃ w, Step u w) := by
  induction n generalizing t with
  | zero =>
    by_cases hv : Value t
    · cases hv with
      | lam A b =>
        simp only [evalFuel.eq_1]
        refine ⟨?_, ?_, ?_⟩
        · intro v h
          cases h
          exact ⟨.refl, .lam A b⟩
        · intro u h; cases h
        · intro u h; cases h
    · have hnlam : ∀ A b, t = .lam A b → False := by
        intro A b h
        subst t
        exact hv (.lam A b)
      rw [evalFuel.eq_2 0 t hnlam]
      cases hn : nextStep t with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro v h; cases h
        · intro u h
          cases h
          exact ⟨.refl, (next_none_iff_normal t).mp hn, hv⟩
        · intro u h; cases h
      | some w =>
        refine ⟨?_, ?_, ?_⟩
        · intro v h; cases h
        · intro u h; cases h
        · intro u h
          cases h
          exact ⟨.refl, hv, w, (next_iff_step t w).mp hn⟩
  | succ n ih =>
    by_cases hv : Value t
    · cases hv with
      | lam A b =>
        simp only [evalFuel.eq_1]
        refine ⟨?_, ?_, ?_⟩
        · intro v h
          cases h
          exact ⟨.refl, .lam A b⟩
        · intro u h; cases h
        · intro u h; cases h
    · have hnlam : ∀ A b, t = .lam A b → False := by
        intro A b h
        subst t
        exact hv (.lam A b)
      rw [evalFuel.eq_2 (n + 1) t hnlam]
      cases hn : nextStep t with
      | none =>
        refine ⟨?_, ?_, ?_⟩
        · intro v h; cases h
        · intro u h
          cases h
          exact ⟨.refl, (next_none_iff_normal t).mp hn, hv⟩
        · intro u h; cases h
      | some w =>
        have hs := (next_iff_step t w).mp hn
        refine ⟨?_, ?_, ?_⟩
        · intro v h
          obtain ⟨htrace, hvalue⟩ := (ih w).1 v h
          exact ⟨htrace.head hs, hvalue⟩
        · intro u h
          obtain ⟨htrace, hnormal, hnonvalue⟩ := (ih w).2.1 u h
          exact ⟨htrace.head hs, hnormal, hnonvalue⟩
        · intro u h
          obtain ⟨htrace, hnonvalue, hstep⟩ := (ih w).2.2 u h
          exact ⟨htrace.head hs, hnonvalue, hstep⟩

theorem trace_complete {t v : Raw} (h : Steps t v) (hv : Value v) :
    ∃ N : Nat, ∀ n, N ≤ n → evalFuel n t = .done v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, ?_⟩
    intro n _
    cases hv with
    | lam A b => exact evalFuel.eq_1 n A b
  | @head t u htu huv ih =>
    obtain ⟨N, hN⟩ := ih
    refine ⟨N + 1, ?_⟩
    intro n hn
    have hnv : ¬ Value t := fun hvalue => hvalue.no_step u htu
    have hnlam : ∀ A b, t = .lam A b → False := by
      intro A b h
      subst t
      exact hnv (.lam A b)
    cases n with
    | zero => omega
    | succ n =>
      rw [evalFuel.eq_2 (n + 1) t hnlam, (next_iff_step t u).mpr htu]
      exact hN n (Nat.le_of_succ_le_succ hn)

theorem typed_eventual {t : Raw} {A : Ty} (ht : HasType [] t A) :
    ∃ v N, Value v ∧ HasType [] v A ∧ ∀ n, N ≤ n → evalFuel n t = .done v := by
  obtain ⟨v, htrace, hv, hrv⟩ := (closed_typed_reducible ht).returns
  obtain ⟨N, hN⟩ := trace_complete htrace hv
  exact ⟨v, N, hv, hrv.typing, hN⟩

theorem terminal_stability {n m : Nat} (hnm : n ≤ m) (t : Raw) :
    (∀ v, evalFuel n t = .done v → evalFuel m t = .done v) ∧
    (∀ u, evalFuel n t = .stuck u → evalFuel m t = .stuck u) := by
  induction n generalizing m t with
  | zero =>
    by_cases hv : Value t
    · cases hv with
      | lam A b =>
        simp only [evalFuel.eq_1]
        exact ⟨fun _ h => h, fun _ h => h⟩
    · have hnlam : ∀ A b, t = .lam A b → False := by
        intro A b h
        subst t
        exact hv (.lam A b)
      rw [evalFuel.eq_2 0 t hnlam]
      cases hn : nextStep t with
      | none =>
        rw [evalFuel.eq_2 m t hnlam, hn]
        exact ⟨fun _ h => h, fun _ h => h⟩
      | some w =>
        constructor
        · intro v h; cases h
        · intro u h; cases h
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hv : Value t
      · cases hv with
        | lam A b =>
          simp only [evalFuel.eq_1]
          exact ⟨fun _ h => h, fun _ h => h⟩
      · have hnlam : ∀ A b, t = .lam A b → False := by
          intro A b h
          subst t
          exact hv (.lam A b)
        rw [evalFuel.eq_2 (n + 1) t hnlam, evalFuel.eq_2 (m + 1) t hnlam]
        cases hn : nextStep t with
        | none => exact ⟨fun _ h => h, fun _ h => h⟩
        | some w => exact ih (Nat.le_of_succ_le_succ hnm) w

end Lemmatheca.TypeTheory.STLC.CBV
