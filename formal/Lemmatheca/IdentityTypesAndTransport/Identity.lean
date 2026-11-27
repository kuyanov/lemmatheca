import Mathlib.Data.Fin.Basic
import Mathlib.Data.Sigma.Basic

/-! A Type-valued identity family and specified elimination programs.
Ordinary Lean equality is related explicitly by toEq/fromEq, not used as
an unannounced substitute for the family. -/

universe u v w

namespace Lemmatheca.TypeTheory.Identity

inductive Id {A : Type u} (a : A) : A → Type u
  | refl : Id a a

/-- Transport by the full motive-dependent recursor of the identity family. -/
def transport {A : Type u} (B : A → Type v) {a b : A}
    (p : Id a b) (x : B a) : B b :=
  match p with
  | .refl => x

def inv {A : Type u} {a b : A} (p : Id a b) : Id b a :=
  match p with
  | .refl => .refl

/-- The second path is the recursive input, so concatenation with reflexivity computes. -/
def concat {A : Type u} {a b c : A} (p : Id a b) (q : Id b c) : Id a c :=
  match q with
  | .refl => p

def ap {A : Type u} {D : Type v} (f : A → D) {a b : A}
    (p : Id a b) : Id (f a) (f b) :=
  match p with
  | .refl => .refl

def apd {A : Type u} {B : A → Type v} (s : (a : A) → B a)
    {a b : A} (p : Id a b) : Id (transport B p (s a)) (s b) :=
  match p with
  | .refl => .refl

def castFin {n m : Nat} (p : Id n m) (i : Fin n) : Fin m :=
  transport Fin p i

def pairPath {A : Type u} {B : A → Type v} {a : A} {x : B a} :
    {b : A} → (p : Id a b) → {y : B b} →
      Id (transport B p x) y → Id (Sigma.mk a x) (Sigma.mk b y)
  | _, .refl, _, q => ap (fun y => Sigma.mk a y) q

theorem toEq {A : Type u} {a b : A} (p : Id a b) : a = b :=
  match p with
  | .refl => rfl

def fromEq {A : Type u} {a b : A} (e : a = b) : Id a b :=
  match e with
  | rfl => Id.refl

-- The following are proof targets, including Type-valued witnesses.

def castFin_value {n m : Nat} (p : Id n m) (i : Fin n) :
    Id (castFin p i).val i.val := by 
  cases p
  exact .refl

def refl_concat {A : Type u} {a b : A} (p : Id a b) :
    Id (concat (.refl : Id a a) p) p := by 
  cases p
  exact .refl

def concat_refl {A : Type u} {a b : A} (p : Id a b) :
    Id (concat p (.refl : Id b b)) p := by 
  exact .refl

def concat_inv {A : Type u} {a b : A} (p : Id a b) :
    Id (concat p (inv p)) (.refl : Id a a) := by 
  cases p
  exact .refl

def inv_concat {A : Type u} {a b : A} (p : Id a b) :
    Id (concat (inv p) p) (.refl : Id b b) := by 
  cases p
  exact .refl

def concat_assoc {A : Type u} {a b c d : A}
    (p : Id a b) (q : Id b c) (r : Id c d) :
    Id (concat (concat p q) r) (concat p (concat q r)) := by 
  cases r
  exact .refl

def inv_inv {A : Type u} {a b : A} (p : Id a b) :
    Id (inv (inv p)) p := by 
  cases p
  exact .refl

def ap_id {A : Type u} {a b : A} (p : Id a b) :
    Id (ap id p) p := by 
  cases p
  exact .refl

def ap_comp {A : Type u} {D : Type v} {E : Type w}
    (f : A → D) (g : D → E) {a b : A} (p : Id a b) :
    Id (ap (g ∘ f) p) (ap g (ap f p)) := by 
  cases p
  exact .refl

def ap_concat {A : Type u} {D : Type v} (f : A → D)
    {a b c : A} (p : Id a b) (q : Id b c) :
    Id (ap f (concat p q)) (concat (ap f p) (ap f q)) := by 
  cases q
  exact .refl

def transport_const {A : Type u} {D : Type v} {a b : A}
    (p : Id a b) (x : D) : Id (transport (fun _ : A => D) p x) x := by 
  cases p
  exact .refl

def transport_concat {A : Type u} (B : A → Type v) {a b c : A}
    (p : Id a b) (q : Id b c) (x : B a) :
    Id (transport B (concat p q) x) (transport B q (transport B p x)) := by 
  cases q
  exact .refl

def transport_inv_left {A : Type u} (B : A → Type v) {a b : A}
    (p : Id a b) (x : B a) :
    Id (transport B (inv p) (transport B p x)) x := by 
  cases p
  exact .refl

def transport_inv_right {A : Type u} (B : A → Type v) {a b : A}
    (p : Id a b) (y : B b) :
    Id (transport B p (transport B (inv p) y)) y := by 
  cases p
  exact .refl

def transport_reindex {A : Type u} {D : Type v} (f : A → D)
    (B : D → Type w) {a b : A} (p : Id a b) (x : B (f a)) :
    Id (transport (B ∘ f) p x) (transport B (ap f p) x) := by 
  cases p
  exact .refl

def fiberMap_transport {A : Type u} {B : A → Type v} {C : A → Type w}
    (h : (a : A) → B a → C a) {a b : A} (p : Id a b) (x : B a) :
    Id (transport C p (h a x)) (h b (transport B p x)) := by 
  cases p
  exact .refl

def ap_fst_pairPath {A : Type u} {B : A → Type v} {a b : A}
    {x : B a} {y : B b} (p : Id a b) (q : Id (transport B p x) y) :
    Id (ap Sigma.fst (pairPath p q)) p := by 
  cases p
  cases q
  exact .refl

def fromEq_toEq {A : Type u} {a b : A} (p : Id a b) :
    Id (fromEq (toEq p)) p := by 
  cases p
  exact .refl

theorem toEq_fromEq {A : Type u} {a b : A} (e : a = b) :
    toEq (fromEq e) = e := by 
  cases e
  rfl

theorem transport_fromEq {A : Type u} (B : A → Type v) {a b : A}
    (e : a = b) (x : B a) : transport B (fromEq e) x = Eq.ndrec x e := by 
  cases e
  rfl

def ap_const {A : Type u} {D : Type v} (c : D) {a b : A} (p : Id a b) :
    Id (ap (fun _ : A => c) p) (.refl : Id c c) := by 
  cases p
  exact .refl

end Lemmatheca.TypeTheory.Identity
