import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Basic
import Lemmatheca.DependentFunctionTypes.Basic

/-! Explicit programs on native dependent pairs and their pointwise laws.
The primitive family, constructor, projections and eliminator are Lean's Sigma.
No raw dependent calculus or logical-strength encoding is introduced. -/

universe u v w x u' v' u'' v''

namespace Lemmatheca.TypeTheory.DependentPairs

theorem map_identity {A : Type u} {B : A → Type v} (p : Sigma B) :
    Sigma.map id (fun _ b => b) p = p := by
  cases p
  rfl

theorem map_composition {A : Type u} {A' : Type u'} {A'' : Type u''}
    {B : A → Type v} {B' : A' → Type v'} {B'' : A'' → Type v''}
    (f : A → A') (g : (a : A) → B a → B' (f a))
    (f' : A' → A'') (g' : (a' : A') → B' a' → B'' (f' a'))
    (p : Sigma B) :
    Sigma.map f' g' (Sigma.map f g p) =
      Sigma.map (f' ∘ f) (fun a b => g' (f a) (g a b)) p := by
  cases p
  rfl

theorem map_constant_product {A : Type u} {D : Type v}
    {A' : Type u'} {D' : Type v'} (f : A → A') (g : D → D')
    (p : Sigma (fun _ : A => D)) :
    Equiv.sigmaEquivProd A' D' (Sigma.map f (fun _ => g) p) =
      Prod.map f g (Equiv.sigmaEquivProd A D p) := by
  cases p
  rfl

/-- Retain the index explicitly beside a value of the supplied section. -/
def packageSection {A : Type u} {B : A → Type v}
    (s : (a : A) → B a) (a : A) : Sigma B := ⟨a, s a⟩

theorem packageSection_first {A : Type u} {B : A → Type v}
    (s : (a : A) → B a) (a : A) : (packageSection s a).1 = a := by
  rfl

theorem packageSection_second {A : Type u} {B : A → Type v}
    (s : (a : A) → B a) (a : A) : (packageSection s a).2 = s a := by
  rfl

theorem map_packageSection {A : Type u} {B : A → Type v} {D : A → Type w}
    (h : (a : A) → B a → D a) (s : (a : A) → B a) (a : A) :
    Sigma.map id h (packageSection s a) =
      packageSection (DependentFunctions.mapSection h s) a := by
  rfl

/-- Separate witnesses already supplied at every input from their accompanying data. -/
def splitWitnesses {A : Type u} {B : A → Type v}
    {R : (a : A) → B a → Type w}
    (g : (a : A) → Sigma (R a)) :
    Sigma (fun f : (a : A) → B a => (a : A) → R a (f a)) :=
  ⟨fun a => (g a).1, fun a => (g a).2⟩

/-- Reassemble each witness with its supplied accompanying field. -/
def joinWitnesses {A : Type u} {B : A → Type v}
    {R : (a : A) → B a → Type w}
    (p : Sigma (fun f : (a : A) → B a => (a : A) → R a (f a))) :
    (a : A) → Sigma (R a) :=
  fun a => ⟨p.1 a, p.2 a⟩

theorem join_split_apply {A : Type u} {B : A → Type v}
    {R : (a : A) → B a → Type w}
    (g : (a : A) → Sigma (R a)) (a : A) :
    joinWitnesses (splitWitnesses g) a = g a := by
  exact Sigma.eta (g a)

theorem split_join_first_apply {A : Type u} {B : A → Type v}
    {R : (a : A) → B a → Type w}
    (f : (a : A) → B a) (r : (a : A) → R a (f a)) (a : A) :
    (splitWitnesses (joinWitnesses ⟨f, r⟩)).1 a = f a := by
  rfl

theorem split_join_second_apply {A : Type u} {B : A → Type v}
    {R : (a : A) → B a → Type w}
    (f : (a : A) → B a) (r : (a : A) → R a (f a)) (a : A) :
    (splitWitnesses (joinWitnesses ⟨f, r⟩)).2 a = r a := by
  rfl

end Lemmatheca.TypeTheory.DependentPairs
