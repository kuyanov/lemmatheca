import Mathlib.Logic.Function.Basic

/-! Native dependent functions and their explicitly specified operations.
These definitions do not encode a separate raw dependent lambda calculus. -/

universe u v w x y z

namespace Lemmatheca.TypeTheory.DependentFunctions

abbrev Family (A : Type u) := A → Type v

abbrev Section {A : Type u} (B : A → Type v) : Type (max u v) :=
  (a : A) → B a

abbrev FiberMap {A : Type u} (B : A → Type v) (C : A → Type w) :=
  (a : A) → B a → C a

def fiberIdentity {A : Type u} (B : A → Type v) : FiberMap B B :=
  fun _ b => b

def fiberCompose {A : Type u} {B : A → Type v} {C : A → Type w}
    {D : A → Type x} (k : FiberMap C D) (h : FiberMap B C) : FiberMap B D :=
  fun a b => k a (h a b)

def mapSection {A : Type u} {B : A → Type v} {C : A → Type w}
    (h : FiberMap B C) (s : Section B) : Section C :=
  fun a => h a (s a)

def reindexFamily {A : Type u} {E : Type x} (r : E → A)
    (B : A → Type v) : E → Type v :=
  fun e => B (r e)

def reindexSection {A : Type u} {E : Type x} {B : A → Type v}
    (r : E → A) (s : Section B) : Section (reindexFamily r B) :=
  fun e => s (r e)

def reindexFiberMap {A : Type u} {E : Type x} {B : A → Type v}
    {C : A → Type w} (r : E → A) (h : FiberMap B C) :
    FiberMap (reindexFamily r B) (reindexFamily r C) :=
  fun e b => h (r e) b

def PointwiseEqual {A : Type u} {B : A → Type v} (s t : Section B) : Prop :=
  ∀ a, s a = t a

/-- The formulation of the principle only; no theorem asserting it is used. -/
def FunctionExtensionality (A : Type u) (B : A → Type v) : Prop :=
  ∀ s t : Section B, PointwiseEqual s t → s = t

theorem mapSection_identity {A : Type u} {B : A → Type v}
    (s : Section B) (a : A) : mapSection (fiberIdentity B) s a = s a := by
  rfl

theorem mapSection_composition {A : Type u} {B : A → Type v} {C : A → Type w}
    {D : A → Type x} (h : FiberMap B C) (k : FiberMap C D) (s : Section B) (a : A) :
    mapSection (fiberCompose k h) s a = mapSection k (mapSection h s) a := by
  rfl

theorem reindexFamily_identity {A : Type u} (B : A → Type v) (a : A) :
    reindexFamily id B a = B a := by
  rfl

theorem reindexFamily_composition {A : Type u} {E : Type x} {F : Type y}
    (r : E → A) (q : F → E) (B : A → Type v) (f : F) :
    reindexFamily q (reindexFamily r B) f = reindexFamily (r ∘ q) B f := by
  rfl

theorem reindexFamily_constant {A : Type u} {E : Type x}
    (B : A → Type v) (a₀ : A) (e : E) :
    reindexFamily (Function.const E a₀) B e = B a₀ := by
  rfl

theorem reindexSection_identity {A : Type u} {B : A → Type v}
    (s : Section B) (a : A) : reindexSection id s a = s a := by
  rfl

theorem reindexSection_composition {A : Type u} {E : Type x} {F : Type y}
    {B : A → Type v} (r : E → A) (q : F → E) (s : Section B) (f : F) :
    reindexSection q (reindexSection r s) f = reindexSection (r ∘ q) s f := by
  rfl

theorem reindexSection_constant {A : Type u} {E : Type x} {B : A → Type v}
    (s : Section B) (a₀ : A) (e : E) :
    reindexSection (Function.const E a₀) s e = s a₀ := by
  rfl

theorem mapSection_reindex {A : Type u} {E : Type x}
    {B : A → Type v} {C : A → Type w} (r : E → A)
    (h : FiberMap B C) (s : Section B) (e : E) :
    reindexSection r (mapSection h s) e =
      mapSection (reindexFiberMap r h) (reindexSection r s) e := by
  rfl

end Lemmatheca.TypeTheory.DependentFunctions
