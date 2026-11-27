import Lemmatheca.PointwiseHomotopiesAndInversePrograms.Homotopies

/-! Type-valued contractions and fibers with specified centers and selected maps. -/

universe u v

namespace Lemmatheca.TypeTheory.Contractions

open Identity Homotopies

def Contr (A : Type u) : Type u := (c : A) × ((x : A) → Id c x)

def AllPaths (A : Type u) : Type u := (x y : A) → Id x y

def between {A : Type u} (C : Contr A) (x y : A) : Id x y := by
  exact concat (inv (C.2 x)) (C.2 y)

theorem between_spec {A : Type u} (C : Contr A) (x y : A) :
    between C x y = concat (inv (C.2 x)) (C.2 y) := by
  rfl

def ofPointAndPaths {A : Type u} (a : A) (q : AllPaths A) : Contr A := by
  exact ⟨a, fun x => q a x⟩

theorem ofPointAndPaths_spec {A : Type u} (a : A) (q : AllPaths A) :
    ofPointAndPaths a q = ⟨a, fun x => q a x⟩ := by
  rfl

def unitPath (x : PUnit.{1}) : Id PUnit.unit x := by
  cases x
  exact Id.refl

theorem unitPath_star : unitPath PUnit.unit = Id.refl := by
  rfl

def toUnit {A : Type u} (_ : A) : PUnit.{1} := PUnit.unit

def centerReturn {A : Type u} (C : Contr A) (_ : PUnit.{1}) : A := C.1

def unitInverseLaws {A : Type u} (C : Contr A) :
    InverseLaws (@toUnit A) (centerReturn C) := by
  exact (unitPath, C.2)

theorem unitInverseLaws_spec {A : Type u} (C : Contr A) :
    unitInverseLaws C = (unitPath, C.2) := by
  rfl

def ofUnitInverse {A : Type u} (q : InverseData (@toUnit A)) : Contr A := by
  exact ⟨q.1 PUnit.unit, q.2.2⟩

theorem ofUnitInverse_spec {A : Type u} (q : InverseData (@toUnit A)) :
    ofUnitInverse q = ⟨q.1 PUnit.unit, q.2.2⟩ := by
  rfl

def productContraction {A : Type u} {B : Type v} (C : Contr A) (D : Contr B) :
    (p : A × B) → Id (C.1, D.1) p := by
  intro p
  rcases p with ⟨x, y⟩
  exact concat (ap (fun z => (z, D.1)) (C.2 x))
    (ap (fun z => (x, z)) (D.2 y))

theorem productContraction_pair {A : Type u} {B : Type v}
    (C : Contr A) (D : Contr B) (x : A) (y : B) :
    productContraction C D (x, y) =
      concat (ap (fun z => (z, D.1)) (C.2 x))
        (ap (fun z => (x, z)) (D.2 y)) := by
  rfl

def RetractionData {A : Type u} {B : Type v} (r : A → B) :
    Type (max u v) := (s : B → A) × Homotopy (r ∘ s) id

def retractContraction {A : Type u} {B : Type v} (C : Contr A)
    (r : A → B) (s : B → A) (ε : Homotopy (r ∘ s) id) :
    (b : B) → Id (r C.1) b := by
  intro b
  exact concat (ap r (C.2 (s b))) (ε b)

theorem retractContraction_apply {A : Type u} {B : Type v} (C : Contr A)
    (r : A → B) (s : B → A) (ε : Homotopy (r ∘ s) id) (b : B) :
    retractContraction C r s ε b = concat (ap r (C.2 (s b))) (ε b) := by
  rfl

def BasedTotal {A : Type u} (a : A) : Type u := (x : A) × Id a x

def basedContraction {A : Type u} (a : A) :
    (z : BasedTotal a) → Id (⟨a, Id.refl⟩ : BasedTotal a) z := by
  intro z
  rcases z with ⟨x, p⟩
  cases p
  exact Id.refl

theorem basedContraction_refl {A : Type u} (a : A) :
    basedContraction a ⟨a, Id.refl⟩ = Id.refl := by
  rfl

def Fiber {A : Type u} {B : Type v} (f : A → B) (b : B) :
    Type (max u v) := (a : A) × Id (f a) b

def FiberContractions {A : Type u} {B : Type v} (f : A → B) :
    Type (max u v) := (b : B) → Contr (Fiber f b)

def identityFiberContraction {A : Type u} (b : A) :
    (z : Fiber (@id A) b) → Id (⟨b, Id.refl⟩ : Fiber id b) z := by
  intro z
  rcases z with ⟨a, p⟩
  cases p
  exact Id.refl

theorem identityFiberContraction_refl {A : Type u} (b : A) :
    identityFiberContraction b ⟨b, Id.refl⟩ = Id.refl := by
  rfl

def selectedInverse {A : Type u} {B : Type v} {f : A → B}
    (C : FiberContractions f) (b : B) : A := (C b).1.1

def selectedInverseLaws {A : Type u} {B : Type v} {f : A → B}
    (C : FiberContractions f) : InverseLaws f (selectedInverse C) := by
  exact (fun b => (C b).1.2,
    fun a => ap (fun z : Fiber f (f a) => z.1) ((C (f a)).2 ⟨a, Id.refl⟩))

theorem selectedInverseLaws_spec {A : Type u} {B : Type v} {f : A → B}
    (C : FiberContractions f) :
    selectedInverseLaws C =
      (fun b => (C b).1.2,
       fun a => ap (fun z : Fiber f (f a) => z.1) ((C (f a)).2 ⟨a, Id.refl⟩)) := by
  rfl

end Lemmatheca.TypeTheory.Contractions
