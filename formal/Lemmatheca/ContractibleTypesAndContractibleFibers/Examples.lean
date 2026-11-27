import Lemmatheca.ContractibleTypesAndContractibleFibers.Contractions

namespace Lemmatheca.Entry.ContractibleTypesAndContractibleFibers

open Lemmatheca.TypeTheory.Identity
open Lemmatheca.TypeTheory.Contractions

theorem empty_not_contractible : IsEmpty (Contr PEmpty.{u + 1}) := by
  refine ⟨?_⟩
  intro C
  exact PEmpty.elim C.1

theorem bool_not_contractible : IsEmpty (Contr Bool) := by
  refine ⟨?_⟩
  intro C
  cases toEq (between C false true)

def emptyAllPaths : AllPaths PEmpty.{u + 1} := by
  intro x
  exact PEmpty.elim x

def discardFiberPoint (u : PUnit.{1}) : Fiber (@toUnit Bool) u := by
  cases u
  exact ⟨false, Id.refl⟩

theorem discardFiberPoint_star :
    discardFiberPoint PUnit.unit = ⟨false, Id.refl⟩ := by
  rfl

theorem discardFiber_not_contractible :
    IsEmpty (Contr (Fiber (@toUnit Bool) PUnit.unit)) := by
  refine ⟨?_⟩
  intro C
  have p := between C ⟨false, Id.refl⟩ ⟨true, Id.refl⟩
  cases toEq (ap (fun z : Fiber (@toUnit Bool) PUnit.unit => z.1) p)

end Lemmatheca.Entry.ContractibleTypesAndContractibleFibers
