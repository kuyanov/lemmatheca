import Lemmatheca.BetaReductionAndTypePreservationForSimplyTypedLambdaTerms.Reduction
import Lemmatheca.IntuitionisticPropositionalDeduction.Deduction

/-! Three-rule implicational proof data and its exact shared-STLC readback. -/
namespace Lemmatheca.TypeTheory.STLC.Implicational

open Lemmatheca.MathematicalLogic.Propositional

/-- The same atom/arrow tree in the corpus's full propositional syntax. -/
def formula : Ty → PropFormula Nat
  | .atom i => .atom i
  | .arrow A B => .impl (formula A) (formula B)

/-- Positions are forgotten only at the boundary to the set-context calculus. -/
def context (Γ : Ctx) : Set (PropFormula Nat) :=
  {P | ∃ i A, Lookup Γ i A ∧ P = formula A}

/-- Proof trees with exactly assumption, implication introduction and elimination. -/
inductive Deduction : Ctx → Ty → Type where
  | hyp {Γ : Ctx} {A : Ty} (i : Nat) : Lookup Γ i A → Deduction Γ A
  | intro {Γ : Ctx} {A B : Ty} : Deduction (A :: Γ) B → Deduction Γ (.arrow A B)
  | elim {Γ : Ctx} {A B : Ty} :
      Deduction Γ (.arrow A B) → Deduction Γ A → Deduction Γ B

/-- This is an operation on supplied Type-valued proof data, not a search. -/
def readback {Γ : Ctx} {A : Ty} : Deduction Γ A → Raw
  | .hyp i _ => .var i
  | @Deduction.intro _ A _ d => .lam A (readback d)
  | .elim d e => .app (readback d) (readback e)

theorem formula_injective : Function.Injective formula := by
  intro A
  induction A with
  | atom i =>
    intro B h
    cases B with
    | atom j => exact congrArg Ty.atom (PropFormula.atom.inj h)
    | arrow B C => cases h
  | arrow A B ihA ihB =>
    intro C h
    cases C with
    | atom i => cases h
    | arrow C D =>
      have hCD := PropFormula.impl.inj h
      exact congrArg₂ Ty.arrow (ihA hCD.1) (ihB hCD.2)

theorem context_nil : context [] = ∅ := by
  ext P
  simp [context, Lookup]

theorem context_cons (A : Ty) (Γ : Ctx) :
    context (A :: Γ) = insert (formula A) (context Γ) := by
  ext P
  change (∃ i T, Lookup (A :: Γ) i T ∧ P = formula T) ↔
    P = formula A ∨ ∃ i T, Lookup Γ i T ∧ P = formula T
  constructor
  · rintro ⟨i, T, hi, rfl⟩
    cases i with
    | zero =>
      have h : A = T := Option.some.inj hi
      subst T
      exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, T, hi, rfl⟩
  · rintro (h | ⟨i, T, hi, h⟩)
    · exact ⟨0, A, rfl, h⟩
    · exact ⟨i + 1, T, hi, h⟩

theorem readback_typing {Γ : Ctx} {A : Ty} (d : Deduction Γ A) :
    HasType Γ (readback d) A := by
  induction d with
  | hyp i hi => exact HasType.var hi
  | intro d ih => exact HasType.lam ih
  | elim d e ihd ihe => exact HasType.app ihd ihe

theorem correspondence {Γ : Ctx} {t : Raw} {A : Ty} :
    HasType Γ t A ↔ ∃ d : Deduction Γ A, readback d = t := by
  constructor
  · intro h
    induction h with
    | var hi => exact ⟨.hyp _ hi, rfl⟩
    | lam h ih =>
      rcases ih with ⟨d, hd⟩
      exact ⟨.intro d, by simp [readback, hd]⟩
    | app hf hu ihf ihu =>
      rcases ihf with ⟨d, hd⟩
      rcases ihu with ⟨e, he⟩
      exact ⟨.elim d e, by simp [readback, hd, he]⟩
  · rintro ⟨d, rfl⟩
    exact readback_typing d

theorem replacement {Γ : Ctx} {A B : Ty}
    (d : Deduction (A :: Γ) B) (e : Deduction Γ A) :
    ∃ r : Deduction Γ B, readback r = subst0 (readback d) (readback e) := by
  exact correspondence.mp (subst0_typing (readback_typing d) (readback_typing e))

theorem principal_detour {Γ : Ctx} {A B : Ty}
    (d : Deduction (A :: Γ) B) (e : Deduction Γ A) :
    ∃ r : Deduction Γ B,
      Beta (readback (Deduction.elim (Deduction.intro d) e)) (readback r) ∧
        readback r = subst0 (readback d) (readback e) := by
  rcases replacement d e with ⟨r, hr⟩
  refine ⟨r, ?_, hr⟩
  rw [hr]
  exact Beta.beta A (readback d) (readback e)

theorem native_inclusion {Γ : Ctx} {A : Ty} (d : Deduction Γ A) :
    Lemmatheca.ProofTheory.Intuitionistic.Derives (context Γ) (formula A) := by
  induction d with
  | hyp i hi =>
    exact Lemmatheca.ProofTheory.Intuitionistic.Derives.assumption ⟨i, _, hi, rfl⟩
  | @intro Γ A B d ih =>
    rw [context_cons] at ih
    exact Lemmatheca.ProofTheory.Intuitionistic.Derives.implIntro ih
  | elim d e ihd ihe =>
    exact Lemmatheca.ProofTheory.Intuitionistic.Derives.implElim ihd ihe

theorem no_atomic_deduction (i : Nat) : ¬ Nonempty (Deduction [] (.atom i)) := by
  rintro ⟨d⟩
  have h := native_inclusion d
  rw [context_nil] at h
  have hv := Lemmatheca.ProofTheory.Intuitionistic.boolean_sound h (fun _ => false)
    (by intro P hP; cases hP)
  simp [formula, eval] at hv

end Lemmatheca.TypeTheory.STLC.Implicational
