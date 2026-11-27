import Lemmatheca.IdentityTypesAndTransport.Identity
import Lemmatheca.ProductsUnitAndEmptyTypes.Programs

/-! Pointwise Type-valued identity witnesses and inverse laws for specified maps. -/

universe u v w x

namespace Lemmatheca.TypeTheory.Homotopies

open Identity

def Homotopy {A : Type u} {B : A → Type v} (f g : (a : A) → B a) :
    Type (max u v) := (a : A) → Id (f a) (g a)

def reflHomotopy {A : Type u} {B : A → Type v} (f : (a : A) → B a) :
    Homotopy f f := by
  exact fun _ => Id.refl

theorem reflHomotopy_apply {A : Type u} {B : A → Type v}
    (f : (a : A) → B a) (a : A) : reflHomotopy f a = Id.refl := by
  rfl

def inverseHomotopy {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) : Homotopy g f := by
  exact fun a => inv (H a)

theorem inverseHomotopy_apply {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) (a : A) :
    inverseHomotopy H a = inv (H a) := by
  rfl

def concatHomotopy {A : Type u} {B : A → Type v}
    {f g h : (a : A) → B a} (H : Homotopy f g) (K : Homotopy g h) :
    Homotopy f h := by
  exact fun a => concat (H a) (K a)

theorem concatHomotopy_apply {A : Type u} {B : A → Type v}
    {f g h : (a : A) → B a} (H : Homotopy f g) (K : Homotopy g h) (a : A) :
    concatHomotopy H K a = concat (H a) (K a) := by
  rfl

def precomposeHomotopy {A : Type u} {B : A → Type v} {C : Type w}
    {f g : (a : A) → B a} (H : Homotopy f g) (r : C → A) :
    Homotopy (fun c => f (r c)) (fun c => g (r c)) := by
  exact fun c => H (r c)

theorem precomposeHomotopy_apply {A : Type u} {B : A → Type v} {C : Type w}
    {f g : (a : A) → B a} (H : Homotopy f g) (r : C → A) (c : C) :
    precomposeHomotopy H r c = H (r c) := by
  rfl

def postcomposeHomotopy {A : Type u} {D : Type v} {E : Type w}
    {f g : A → D} (H : Homotopy f g) (k : D → E) :
    Homotopy (k ∘ f) (k ∘ g) := by
  exact fun a => ap k (H a)

theorem postcomposeHomotopy_apply {A : Type u} {D : Type v} {E : Type w}
    {f g : A → D} (H : Homotopy f g) (k : D → E) (a : A) :
    postcomposeHomotopy H k a = ap k (H a) := by
  rfl

def happly {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (p : Id f g) : Homotopy f g := by
  exact fun a => ap (fun s : (a : A) → B a => s a) p

theorem happly_apply {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (p : Id f g) (a : A) :
    happly p a = ap (fun s : (a : A) → B a => s a) p := by
  rfl

theorem happly_refl {A : Type u} {B : A → Type v}
    (f : (a : A) → B a) (a : A) :
    happly (Id.refl : Id f f) a = Id.refl := by
  rfl

def funPath {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) : Id f g := by
  exact fromEq (funext (fun a => toEq (H a)))

theorem funPath_spec {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) :
    funPath H = fromEq (funext (fun a => toEq (H a))) := by
  rfl

def naturality {A : Type u} {D : Type v} {f g : A → D}
    (H : Homotopy f g) {a b : A} (p : Id a b) :
    Id (concat (H a) (ap g p)) (concat (ap f p) (H b)) := by
  cases p
  exact inv (refl_concat (H a))

/-- Both maps are indices, so every witness refers to the specified reverse map. -/
def InverseLaws {A : Type u} {D : Type v} (f : A → D) (g : D → A) :
    Type (max u v) :=
  Homotopy (f ∘ g) id × Homotopy (g ∘ f) id

def InverseData {A : Type u} {D : Type v} (f : A → D) :
    Type (max u v) := (g : D → A) × InverseLaws f g

def lawsOfPointwiseInverse {A : Type u} {D : Type v}
    {f : A → D} {g : D → A}
    (h : ProductsUnitAndEmptyTypes.PointwiseInverse f g) :
    InverseLaws f g := by
  exact (fun d => fromEq (h.2 d), fun a => fromEq (h.1 a))

theorem lawsOfPointwiseInverse_spec {A : Type u} {D : Type v}
    {f : A → D} {g : D → A}
    (h : ProductsUnitAndEmptyTypes.PointwiseInverse f g) :
    lawsOfPointwiseInverse h =
      (fun d => fromEq (h.2 d), fun a => fromEq (h.1 a)) := by
  rfl

theorem pointwiseInverseOfLaws {A : Type u} {D : Type v}
    {f : A → D} {g : D → A} (L : InverseLaws f g) :
    ProductsUnitAndEmptyTypes.PointwiseInverse f g := by
  exact ⟨fun a => toEq (L.2 a), fun d => toEq (L.1 d)⟩

def compositionLaws {A : Type u} {D : Type v} {E : Type w}
    {f : A → D} {g : D → A} {s : D → E} {t : E → D}
    (L : InverseLaws f g) (K : InverseLaws s t) :
    InverseLaws (s ∘ f) (g ∘ t) := by
  exact (fun e => concat (ap s (L.1 (t e))) (K.1 e),
    fun a => concat (ap g (K.2 (f a))) (L.2 a))

theorem compositionLaws_spec {A : Type u} {D : Type v} {E : Type w}
    {f : A → D} {g : D → A} {s : D → E} {t : E → D}
    (L : InverseLaws f g) (K : InverseLaws s t) :
    compositionLaws L K =
      (fun e => concat (ap s (L.1 (t e))) (K.1 e),
       fun a => concat (ap g (K.2 (f a))) (L.2 a)) := by
  rfl

def compareOneSided {A : Type u} {D : Type v}
    {f : A → D} {g h : D → A}
    (α : Homotopy (f ∘ g) id) (β : Homotopy (h ∘ f) id) :
    Homotopy g h := by
  exact fun d => concat (inv (β (g d))) (ap h (α d))

theorem compareOneSided_apply {A : Type u} {D : Type v}
    {f : A → D} {g h : D → A}
    (α : Homotopy (f ∘ g) id) (β : Homotopy (h ∘ f) id) (d : D) :
    compareOneSided α β d = concat (inv (β (g d))) (ap h (α d)) := by
  rfl

def assembleOneSidedLaws {A : Type u} {D : Type v}
    {f : A → D} {g h : D → A}
    (α : Homotopy (f ∘ g) id) (β : Homotopy (h ∘ f) id) :
    InverseLaws f g := by
  exact (α, fun a => concat (compareOneSided α β (f a)) (β a))

theorem assembleOneSidedLaws_spec {A : Type u} {D : Type v}
    {f : A → D} {g h : D → A}
    (α : Homotopy (f ∘ g) id) (β : Homotopy (h ∘ f) id) :
    assembleOneSidedLaws α β =
      (α, fun a => concat (compareOneSided α β (f a)) (β a)) := by
  rfl

def changeForwardLaws {A : Type u} {D : Type v} {f f' : A → D}
    (H : Homotopy f f') {g : D → A} (L : InverseLaws f g) :
    InverseLaws f' g := by
  exact (fun d => concat (inv (H (g d))) (L.1 d),
    fun a => concat (ap g (inv (H a))) (L.2 a))

theorem changeForwardLaws_spec {A : Type u} {D : Type v} {f f' : A → D}
    (H : Homotopy f f') {g : D → A} (L : InverseLaws f g) :
    changeForwardLaws H L =
      (fun d => concat (inv (H (g d))) (L.1 d),
       fun a => concat (ap g (inv (H a))) (L.2 a)) := by
  rfl

def dependentViaLeft {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) {a b : A} (p : Id a b) :
    Id (transport B p (f a)) (g b) := by
  exact concat (ap (transport B p) (H a)) (apd g p)

theorem dependentViaLeft_spec {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) {a b : A} (p : Id a b) :
    dependentViaLeft H p =
      concat (ap (transport B p) (H a)) (apd g p) := by
  rfl

def dependentViaRight {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) {a b : A} (p : Id a b) :
    Id (transport B p (f a)) (g b) := by
  exact concat (apd f p) (H b)

theorem dependentViaRight_spec {A : Type u} {B : A → Type v}
    {f g : (a : A) → B a} (H : Homotopy f g) {a b : A} (p : Id a b) :
    dependentViaRight H p = concat (apd f p) (H b) := by
  rfl

end Lemmatheca.TypeTheory.Homotopies
