import Lemmatheca.UniverseLevelsAndTypeCodes.Programs

namespace Lemmatheca.TypeTheory.UniverseCodes.Examples

universe r

open Code

def numberPack : Sigma El := ⟨.nat, (3 : Nat)⟩

def raisedNumberPack : (c : Code) × ULift.{r} (El c) :=
  ⟨.nat, .up (3 : Nat)⟩

theorem twice_nat_successor_three : twice .nat Nat.succ (3 : Nat) = (5 : Nat) := by
  rfl

theorem numberPack_first : numberPack.1 = Code.nat := by
  rfl

theorem numberPack_second : numberPack.2 = (3 : Nat) := by
  rfl

theorem raisedNumberPack_lowered : (raisedNumberPack.{r}.2).down = (3 : Nat) := by
  rfl

theorem nat_code_ne_one_product_nat : Code.nat ≠ .prod .one .nat := by
  intro h
  cases h

end Lemmatheca.TypeTheory.UniverseCodes.Examples
