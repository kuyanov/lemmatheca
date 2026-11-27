import Lemmatheca.InductiveFamiliesAndLengthIndexedVectors.Programs

namespace Lemmatheca.Entry.InductiveFamiliesAndLengthIndexedVectors
open Lemmatheca.TypeTheory.IndexedVectors
open Lemmatheca.TypeTheory.Identity

universe u

theorem two_element_access {A : Type u} (a b : A) :
    get (.cons a (.cons b .nil)) (0 : Fin 2) = a ∧
    get (.cons a (.cons b .nil)) (1 : Fin 2) = b := by
  exact ⟨rfl, rfl⟩

theorem concrete_append :
    erase (append (.cons 4 (.cons 7 .nil)) (.cons 9 .nil)) = [4, 7, 9] ∧
    append (.cons 4 (.cons 7 .nil)) (.cons 9 .nil) =
      (Vec.cons 4 (.cons 7 (.cons 9 .nil)) : Vec Nat 3) ∧
    get (append (.cons 4 (.cons 7 .nil)) (.cons 9 .nil)) (2 : Fin 3) = 9 := by
  have he : erase (append (.cons 4 (.cons 7 .nil)) (.cons 9 .nil)) = [4, 7, 9] := by
    rw [erase_append]
    rfl
  have hv : append (.cons 4 (.cons 7 .nil)) (.cons 9 .nil) =
      (Vec.cons 4 (.cons 7 (.cons 9 .nil)) : Vec Nat 3) :=
    erase_injective he
  refine ⟨he, hv, ?_⟩
  rw [hv]
  rfl

theorem constant_map_collision :
    (Vec.cons 4 (.cons 7 .nil) : Vec Nat 2) ≠ .cons 7 (.cons 4 .nil) ∧
    map (fun _ : Nat => 0) (.cons 4 (.cons 7 .nil)) = .cons 0 (.cons 0 .nil) ∧
    map (fun _ : Nat => 0) (.cons 7 (.cons 4 .nil)) = .cons 0 (.cons 0 .nil) := by
  refine ⟨?_, rfl, rfl⟩
  intro h
  have hhead : (4 : Nat) = 7 := congrArg head h
  exact (by decide : (4 : Nat) ≠ 7) hhead

theorem swapping_blocks_fails :
    castVec (fromEq (Nat.add_comm 1 1))
      (append (Vec.cons 4 .nil) (.cons 7 .nil)) ≠
      (append (.cons 7 .nil) (.cons 4 .nil) : Vec Nat 2) := by
  intro h
  have hlist := congrArg erase h
  rw [erase_cast, erase_append, erase_append] at hlist
  exact (by decide : ([4, 7] : List Nat) ≠ [7, 4]) hlist

end Lemmatheca.Entry.InductiveFamiliesAndLengthIndexedVectors
