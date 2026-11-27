import Lemmatheca.WellFoundedRecursionAndAccessibility.Recursion

namespace Lemmatheca.TypeTheory.WellFoundedRecursion.Examples

theorem no_nat_lex_measure :
    ¬ ∃ μ : Nat × Nat → Nat,
      ∀ p q, Prod.Lex Nat.lt Nat.lt p q → μ p < μ q := by
  rintro ⟨μ, hμ⟩
  have lower_bound : ∀ n, n ≤ μ (0, n) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hstep := hμ (0, n) (0, n + 1) (Prod.Lex.right 0 (Nat.lt_succ_self n))
      omega
  have hrow := hμ (0, μ (1, 0)) (1, 0) (Prod.Lex.left _ _ (Nat.zero_lt_succ 0))
  have hbound := lower_bound (μ (1, 0))
  omega

theorem divideTwo_seven : divideTwo 7 = (3, 1) := by
  simp only [divideTwo_add_two 5, divideTwo_add_two 3, divideTwo_add_two 1, divideTwo_one]

theorem divideTwo_eight : divideTwo 8 = (4, 0) := by
  simp only [divideTwo_add_two 6, divideTwo_add_two 4, divideTwo_add_two 2,
    divideTwo_add_two 0, divideTwo_zero]

theorem ascending_not_wellFounded : ¬ WellFounded (fun y x : Nat => x < y) := by
  intro w
  have h := (acc_iff_isEmpty_descending_chain (r := fun y x : Nat => x < y) (x := 0)).mp
    (w.apply 0)
  exact h.false ⟨fun n => n, rfl, fun n => Nat.lt_succ_self n⟩

theorem ascending_recursion_nonunique :
    ((fun _ : Nat => false) ≠ (fun _ : Nat => true)) ∧
      (∀ n, (fun _ : Nat => false) n = (fun _ : Nat => false) (n + 1)) ∧
      (∀ n, (fun _ : Nat => true) n = (fun _ : Nat => true) (n + 1)) := by
  refine ⟨?_, (fun _ => rfl), (fun _ => rfl)⟩
  intro h
  have hzero := congrFun h 0
  cases hzero

end Lemmatheca.TypeTheory.WellFoundedRecursion.Examples
