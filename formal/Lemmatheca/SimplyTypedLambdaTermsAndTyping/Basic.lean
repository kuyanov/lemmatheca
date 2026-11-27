import Mathlib.Data.List.Basic

/-! Pure arrow STLC with explicitly annotated, extrinsically typed de Bruijn terms.
Contexts list their newest assumption first. -/
namespace Lemmatheca.TypeTheory.STLC

inductive Ty where
  | atom : Nat → Ty
  | arrow : Ty → Ty → Ty
  deriving DecidableEq, Repr

namespace Ty

def size : Ty → Nat
  | .atom _ => 1
  | .arrow A B => 1 + size A + size B

theorem arrow_ne_left (A B : Ty) : Ty.arrow A B ≠ A := by
  intro h
  have hs := congrArg size h
  simp only [size] at hs
  omega

end Ty

abbrev Ctx := List Ty

/-- The variable at index zero is the head, hence the newest assumption. -/
def Lookup (Γ : Ctx) (n : Nat) (A : Ty) : Prop := Γ[n]? = some A

namespace Lookup

theorem nil (n : Nat) (A : Ty) : ¬ Lookup [] n A := by
  simp [Lookup]

theorem zero (Γ : Ctx) (A : Ty) : Lookup (A :: Γ) 0 A := by
  rfl

theorem succ_iff (Γ : Ctx) (A B : Ty) (n : Nat) :
    Lookup (A :: Γ) (n + 1) B ↔ Lookup Γ n B := by
  rfl

theorem functional {Γ : Ctx} {n : Nat} {A B : Ty}
    (hA : Lookup Γ n A) (hB : Lookup Γ n B) : A = B := by
  exact Option.some.inj (hA.symm.trans hB)

theorem bound {Γ : Ctx} {n : Nat} {A : Ty}
    (h : Lookup Γ n A) : n < Γ.length := by
  exact (List.getElem?_eq_some_iff.mp h).1

end Lookup

inductive Raw where
  | var : Nat → Raw
  | lam : Ty → Raw → Raw
  | app : Raw → Raw → Raw
  deriving DecidableEq, Repr

/-- The number of variables supplied by the context outside the term. -/
def Scoped : Nat → Raw → Prop
  | n, .var i => i < n
  | n, .lam _ t => Scoped (n + 1) t
  | n, .app f u => Scoped n f ∧ Scoped n u

def Closed (t : Raw) : Prop := Scoped 0 t

inductive HasType : Ctx → Raw → Ty → Prop where
  | var {Γ : Ctx} {n : Nat} {A : Ty} :
      Lookup Γ n A → HasType Γ (.var n) A
  | lam {Γ : Ctx} {A B : Ty} {t : Raw} :
      HasType (A :: Γ) t B → HasType Γ (.lam A t) (.arrow A B)
  | app {Γ : Ctx} {A B : Ty} {f u : Raw} :
      HasType Γ f (.arrow A B) → HasType Γ u A → HasType Γ (.app f u) B

namespace HasType

theorem var_iff (Γ : Ctx) (n : Nat) (A : Ty) :
    HasType Γ (.var n) A ↔ Lookup Γ n A := by
  constructor
  · intro h
    cases h with
    | var h => exact h
  · exact HasType.var

theorem lam_iff (Γ : Ctx) (A C : Ty) (t : Raw) :
    HasType Γ (.lam A t) C ↔ ∃ B, C = .arrow A B ∧ HasType (A :: Γ) t B := by
  constructor
  · intro h
    cases h with
    | lam h => exact ⟨_, rfl, h⟩
  · rintro ⟨B, rfl, h⟩
    exact HasType.lam h

theorem app_iff (Γ : Ctx) (f u : Raw) (C : Ty) :
    HasType Γ (.app f u) C ↔ ∃ A, HasType Γ f (.arrow A C) ∧ HasType Γ u A := by
  constructor
  · intro h
    cases h with
    | app hf hu => exact ⟨_, hf, hu⟩
  · rintro ⟨A, hf, hu⟩
    exact HasType.app hf hu

theorem unique {Γ : Ctx} {t : Raw} {A B : Ty}
    (hA : HasType Γ t A) (hB : HasType Γ t B) : A = B := by
  induction hA generalizing B with
  | var hA =>
    cases hB with
    | var hB => exact Lookup.functional hA hB
  | lam hA ih =>
    cases hB with
    | lam hB => exact congrArg (Ty.arrow _) (ih hB)
  | app hf hu ihf ihu =>
    cases hB with
    | app hf' hu' => exact (Ty.arrow.inj (ihf hf')).2

theorem toScoped {Γ : Ctx} {t : Raw} {A : Ty}
    (h : HasType Γ t A) : Scoped Γ.length t := by
  induction h with
  | var h => exact Lookup.bound h
  | lam h ih => exact ih
  | app hf hu ihf ihu => exact ⟨ihf, ihu⟩

theorem closed {t : Raw} {A : Ty} (h : HasType [] t A) : Closed t := by
  exact h.toScoped

end HasType

end Lemmatheca.TypeTheory.STLC
