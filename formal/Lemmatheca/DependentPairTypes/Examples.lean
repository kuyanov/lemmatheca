import Lemmatheca.DependentPairTypes.Programs
import Lemmatheca.DependentFunctionTypes.Examples

namespace Lemmatheca.Entry.DependentPairTypes

abbrev IndexPackage := (n : Nat) × Fin (n + 1)

def indexValue (p : IndexPackage) : Nat := p.2.val

def firstPackage : IndexPackage := ⟨1, (0 : Fin 2)⟩

def secondPackage : IndexPackage := ⟨1, (1 : Fin 2)⟩

theorem package_fields :
    firstPackage.1 = 1 ∧ secondPackage.1 = 1 ∧
      indexValue firstPackage = 0 ∧ indexValue secondPackage = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem packages_distinct : firstPackage ≠ secondPackage := by
  intro h
  have hval : (0 : Nat) = 1 := congrArg indexValue h
  exact Nat.zero_ne_one hval

/-- Increase the stored bound while retaining the selected underlying value. -/
def advance (p : IndexPackage) : IndexPackage := ⟨p.1 + 1, p.2.castSucc⟩

def zeroPackage : IndexPackage := ⟨0, (0 : Fin 1)⟩

theorem advance_value (p : IndexPackage) : indexValue (advance p) = indexValue p := by
  rfl

theorem advance_two : advance ⟨2, (2 : Fin 3)⟩ = ⟨3, (2 : Fin 4)⟩ := by
  rfl

theorem advance_no_zero_preimage (p : IndexPackage) : advance p ≠ zeroPackage := by
  intro h
  have hfirst : p.1 + 1 = 0 := congrArg Sigma.fst h
  exact Nat.succ_ne_zero p.1 hfirst

theorem advance_no_right_inverse :
    ¬ ∃ back : IndexPackage → IndexPackage, ∀ p, advance (back p) = p := by
  rintro ⟨back, hback⟩
  exact advance_no_zero_preimage (back zeroPackage) (hback zeroPackage)

def unshiftedPackage : (n : Nat) × Fin n := ⟨1, (0 : Fin 1)⟩

end Lemmatheca.Entry.DependentPairTypes
