import Mathlib.Data.Prod.Basic
import Mathlib.Logic.Equiv.Prod

/-! Native typed-data programs and their pointwise laws.  These declarations do
not encode an extension of a raw lambda calculus or a function-extensionality
principle. -/

namespace Lemmatheca.TypeTheory.ProductsUnitAndEmptyTypes

universe u v w x

variable {A : Type u} {B : Type v} {C : Type w} {X : Type x}

/-- The two specified functions undo one another at each input. -/
def PointwiseInverse (f : A → B) (g : B → A) : Prop :=
  (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)

/-- Extract two programs from a program returning pairs. -/
def split (f : X → A × B) : (X → A) × (X → B) :=
  (fun x => (f x).1, fun x => (f x).2)

/-- Run the two coordinate programs at their shared input. -/
def merge (p : (X → A) × (X → B)) : X → A × B :=
  fun x => (p.1 x, p.2 x)

theorem merge_split (f : X → A × B) (x : X) :
    merge (split f) x = f x := by
  exact Prod.mk.eta

theorem split_merge_first (r : X → A) (s : X → B) (x : X) :
    (split (merge (r, s))).1 x = r x := by
  rfl

theorem split_merge_second (r : X → A) (s : X → B) (x : X) :
    (split (merge (r, s))).2 x = s x := by
  rfl

theorem coordinates_determine (f : X → A × B) (r : X → A) (s : X → B)
    (hr : ∀ x, (f x).1 = r x) (hs : ∀ x, (f x).2 = s x) (x : X) :
    f x = merge (r, s) x := by
  exact Prod.ext (hr x) (hs x)

/-- Pointwise swap compatibility, without an equality of whole functions. -/
theorem swap_map {A' : Type w} {B' : Type x}
    (f : A → A') (g : B → B') (p : A × B) :
    Prod.swap (Prod.map f g p) = Prod.map g f (Prod.swap p) := by
  cases p
  rfl

/-- Evaluate the composite at a pair; no function extensionality is needed. -/
theorem uncurry_curry_apply (h : A × B → C) (p : A × B) :
    Function.uncurry (Function.curry h) p = h p := by
  cases p
  rfl

theorem curry_uncurry_apply (k : A → B → C) (a : A) (b : B) :
    Function.curry (Function.uncurry k) a b = k a b := by
  rfl

theorem unit_maps_agree (f g : X → PUnit.{u + 1}) (x : X) :
    f x = g x := by
  exact PUnit.ext _ _

/-- Discard the first field, returning its impossible second field. -/
def emptyDrop (p : A × PEmpty.{v + 1}) : PEmpty.{v + 1} := p.2

/-- The specified reverse program uses empty elimination. -/
def emptyInsert (z : PEmpty.{v + 1}) : A × PEmpty.{v + 1} := PEmpty.elim z

theorem empty_inverse :
    PointwiseInverse (@emptyDrop A) (@emptyInsert A) := by
  constructor
  · rintro ⟨a, z⟩
    exact PEmpty.elim z
  · intro z
    exact PEmpty.elim z

theorem empty_maps_agree (f g : PEmpty.{u + 1} → C) (z : PEmpty.{u + 1}) :
    f z = g z := by
  exact PEmpty.elim z

/-- The refutation is the actual application at the unit constructor. -/
def rejectUnitToEmpty (h : PUnit.{u + 1} → PEmpty.{v + 1}) : PEmpty.{v + 1} :=
  h PUnit.unit

/-- Discard just the middle unit field and preserve the two data fields. -/
def discardMiddleUnit (p : (A × PUnit.{w + 1}) × B) : A × B := (p.1.1, p.2)

def insertMiddleUnit (p : A × B) : (A × PUnit.{w + 1}) × B :=
  ((p.1, PUnit.unit), p.2)

theorem middle_unit_inverse :
    PointwiseInverse (@discardMiddleUnit A B) (@insertMiddleUnit A B) := by
  constructor
  · rintro ⟨⟨a, u⟩, b⟩
    cases u
    rfl
  · rintro ⟨a, b⟩
    rfl

end Lemmatheca.TypeTheory.ProductsUnitAndEmptyTypes
