import Lemmatheca.PropositionsAsTypesForImplicationalLogic.Correspondence

/-! Native type-valued models of the existing three-rule typed proof data.
Contexts keep their newest input first. No new object syntax is introduced. -/

universe u

namespace Lemmatheca.TypeTheory.STLC.Semantics

open Implicational

def Interpret (M : Nat → Type u) : Ty → Type u
  | .atom i => M i
  | .arrow A B => Interpret M A → Interpret M B

/-- Only positions with an actual context lookup have a semantic coordinate. -/
abbrev Env (M : Nat → Type u) (Γ : Ctx) : Type u :=
  ∀ {i : Nat} {A : Ty}, Lookup Γ i A → Interpret M A

namespace Env

def empty (M : Nat → Type u) : Env M [] :=
  fun {i A} h => False.elim (Lookup.nil i A h)

def cons {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (a : Interpret M A) (ρ : Env M Γ) : Env M (A :: Γ) :=
  fun {i B} h =>
    match i with
    | 0 => cast (congrArg (Interpret M) (Option.some.inj h)) a
    | n + 1 => ρ ((Lookup.succ_iff Γ A B n).mp h)

def head {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (ρ : Env M (A :: Γ)) : Interpret M A :=
  ρ (Lookup.zero Γ A)

def tail {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (ρ : Env M (A :: Γ)) : Env M Γ :=
  fun {i B} h => ρ ((Lookup.succ_iff Γ A B i).mpr h)

theorem empty_unique {M : Nat → Type u} (ρ : Env M []) : @Eq (Env M []) ρ (empty M) := by
  funext i A h
  exact False.elim (Lookup.nil i A h)

theorem head_cons {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (a : Interpret M A) (ρ : Env M Γ) : head (cons a ρ) = a := by
  rfl

theorem tail_cons {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (a : Interpret M A) (ρ : Env M Γ) : @Eq (Env M Γ) (tail (cons a ρ)) ρ := by
  rfl

theorem cons_head_tail {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    (ρ : Env M (A :: Γ)) : @Eq (Env M (A :: Γ)) (cons (head ρ) (tail ρ)) ρ := by
  funext i B h
  cases i with
  | zero =>
    have hAB : A = B := Option.some.inj h
    cases hAB
    rfl
  | succ i => rfl

theorem isEmpty_cons {M : Nat → Type u} {Γ : Ctx} {A : Ty}
    [IsEmpty (Interpret M A)] : IsEmpty (Env M (A :: Γ)) := by
  refine ⟨fun ρ => ?_⟩
  exact isEmptyElim (head ρ)

end Env

/-- Recursion on supplied Type-valued proof data, not on a Prop typing proof. -/
def eval (M : Nat → Type u) {Γ : Ctx} {A : Ty} :
    Deduction Γ A → Env M Γ → Interpret M A
  | .hyp _ hi, ρ => ρ hi
  | .intro d, ρ => fun a => eval M d (Env.cons a ρ)
  | .elim d e, ρ => eval M d ρ (eval M e ρ)

theorem eval_eq_of_readback_eq (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (d e : Deduction Γ A) (h : readback d = readback e) :
    eval M d = eval M e := by
  induction d with
  | hyp i hi =>
    cases e with
    | hyp j hj =>
      have hij : i = j := Raw.var.inj h
      subst j
      rfl
    | intro e => cases h
    | elim f a => cases h
  | @intro Γ A B d ih =>
    cases e with
    | hyp i hi => cases h
    | intro e =>
      have hb := (Raw.lam.inj h).2
      funext ρ a
      exact congrFun (ih e hb) (Env.cons a ρ)
    | elim f a => cases h
  | @elim Γ A B f a ihf iha =>
    cases e with
    | hyp i hi => cases h
    | intro e => cases h
    | @elim _ C _ g b =>
      have hh := Raw.app.inj h
      have hAC : A = C :=
        HasType.unique (readback_typing a) (by
          rw [hh.2]
          exact readback_typing b)
      subst C
      funext ρ
      change eval M f ρ (eval M a ρ) = eval M g ρ (eval M b ρ)
      rw [ihf g hh.1, iha b hh.2]

def Represented (M : Nat → Type u) (Γ : Ctx) (t : Raw) (A : Ty)
    (f : Env M Γ → Interpret M A) : Prop :=
  ∃ d : Deduction Γ A, readback d = t ∧ f = eval M d

theorem represented_unique_iff_typing (M : Nat → Type u)
    (Γ : Ctx) (t : Raw) (A : Ty) :
    HasType Γ t A ↔ ∃! f : Env M Γ → Interpret M A, Represented M Γ t A f := by
  constructor
  · intro ht
    obtain ⟨d, hd⟩ := correspondence.mp ht
    refine ⟨eval M d, ⟨d, hd, rfl⟩, ?_⟩
    intro f hf
    rcases hf with ⟨e, he, hf⟩
    calc
      f = eval M e := hf
      _ = eval M d := eval_eq_of_readback_eq M e d (he.trans hd.symm)
  · rintro ⟨f, ⟨d, hd, _⟩, _⟩
    rw [← hd]
    exact readback_typing d

end Lemmatheca.TypeTheory.STLC.Semantics
