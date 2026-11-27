import Lemmatheca.ProductsUnitAndEmptyTypes.Programs
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Sum

/-! Native tagged-data programs and pointwise laws. The library sum constructors
and recursors are used directly; this module does not encode a raw-term calculus. -/

namespace Lemmatheca.TypeTheory.SumTypesAndCaseAnalysis

open ProductsUnitAndEmptyTypes

universe u v w x y

variable {A : Type u} {B : Type v} {C : Type w}

/-- A program with the supplied branch outputs agrees at each sum input. -/
theorem case_unique (h : A ⊕ B → C) (f : A → C) (g : B → C)
    (hl : ∀ a, h (Sum.inl a) = f a) (hr : ∀ b, h (Sum.inr b) = g b)
    (s : A ⊕ B) : h s = Sum.elim f g s := by
  cases s with
  | inl a => exact hl a
  | inr b => exact hr b

/-- Swapping tags commutes pointwise with changing the two fields. -/
theorem swap_map {A' : Type x} {B' : Type y} (f : A → A') (g : B → B')
    (s : A ⊕ B) :
    Sum.swap (Sum.map f g s) = Sum.map g f (Sum.swap s) := by
  cases s <;> rfl

/-- Erase the branch tag when the two field types coincide. -/
def eraseTag : A ⊕ A → A := Sum.elim id id

/-- One supplied field gives two distinct inputs with the same erased output. -/
theorem eraseTag_no_left_inverse (a₀ : A) :
    ¬ ∃ G : A → A ⊕ A, ∀ s, G (eraseTag s) = s := by
  rintro ⟨G, h⟩
  have hl := h (Sum.inl a₀)
  have hr := h (Sum.inr a₀)
  exact Sum.inl_ne_inr (hl.symm.trans hr)

/-- The specified inverse to erasure when every field is impossible. -/
def emptyTagInsert (z : PEmpty.{u + 1}) : PEmpty.{u + 1} ⊕ PEmpty.{u + 1} :=
  PEmpty.elim z

theorem empty_tag_inverse :
    PointwiseInverse (@eraseTag PEmpty.{u + 1}) emptyTagInsert := by
  constructor
  · intro s
    cases s with
    | inl z => exact PEmpty.elim z
    | inr z => exact PEmpty.elim z
  · intro z
    exact PEmpty.elim z

/-- Repeat a left field, or separate a right pair into its two tagged fields. -/
def independentTags : A ⊕ (B × C) → (A ⊕ B) × (A ⊕ C) :=
  Sum.elim (fun a => (Sum.inl a, Sum.inl a))
    (fun p => (Sum.inr p.1, Sum.inr p.2))

/-- A pair of different tags is absent from the range of the specified program. -/
theorem independentTags_no_preimage (a₀ : A) (c₀ : C) (s : A ⊕ (B × C)) :
    independentTags s ≠ (Sum.inl a₀, Sum.inr c₀) := by
  intro h
  cases s with
  | inl a => exact Sum.inl_ne_inr (congrArg Prod.snd h)
  | inr p => exact Sum.inr_ne_inl (congrArg Prod.fst h)

theorem independentTags_no_right_inverse (a₀ : A) (c₀ : C) :
    ¬ ∃ J : (A ⊕ B) × (A ⊕ C) → A ⊕ (B × C),
      ∀ q, independentTags (J q) = q := by
  rintro ⟨J, h⟩
  exact independentTags_no_preimage a₀ c₀ (J (Sum.inl a₀, Sum.inr c₀))
    (h (Sum.inl a₀, Sum.inr c₀))

end Lemmatheca.TypeTheory.SumTypesAndCaseAnalysis
