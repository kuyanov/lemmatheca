import Lemmatheca.PointwiseHomotopiesAndInversePrograms.Homotopies

namespace Lemmatheca.Entry.PointwiseHomotopiesAndInversePrograms

open Lemmatheca.TypeTheory.Identity
open Lemmatheca.TypeTheory.Homotopies

def notHomotopy : Homotopy (Bool.not ∘ Bool.not) id := by
  intro b
  cases b <;> exact Id.refl

theorem notHomotopy_false : notHomotopy false = Id.refl := by
  rfl

theorem notHomotopy_true : notHomotopy true = Id.refl := by
  rfl

def swapHomotopy {A : Type u} {D : Type v} :
    Homotopy ((@Prod.swap D A) ∘ (@Prod.swap A D)) id := by
  intro p
  cases p
  exact Id.refl

theorem swapHomotopy_pair {A : Type u} {D : Type v} (a : A) (d : D) :
    swapHomotopy (a, d) = Id.refl := by
  rfl

def unitToBool (_ : PUnit) : Bool := false

def boolToUnit (_ : Bool) : PUnit := PUnit.unit

def unitLeftHomotopy : Homotopy (boolToUnit ∘ unitToBool) id := by
  intro a
  cases a
  exact Id.refl

theorem unitLeftHomotopy_star : unitLeftHomotopy PUnit.unit = Id.refl := by
  rfl

theorem unitToBool_no_inverse : IsEmpty (InverseData unitToBool) := by
  constructor
  rintro ⟨g, α, β⟩
  have impossible : false = true := toEq (α true)
  cases impossible

end Lemmatheca.Entry.PointwiseHomotopiesAndInversePrograms
