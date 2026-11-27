import Lemmatheca.SumTypesAndCaseAnalysis.Programs

namespace Lemmatheca.Entry.SumTypesAndCaseAnalysis

/-- Observe a number-or-switch input with the specified two numeric branches. -/
def observe : ℕ ⊕ Bool → ℕ := Sum.elim (fun n => n + 1) (fun b => cond b 1 0)

theorem observe_left_four : observe (Sum.inl 4) = 5 := by
  rfl

theorem observe_right_true : observe (Sum.inr true) = 1 := by
  rfl

theorem map_left_four :
    Sum.map (fun n : ℕ => n + 1) Bool.not (Sum.inl 4) = Sum.inl 5 := by
  rfl

theorem map_right_true :
    Sum.map (fun n : ℕ => n + 1) Bool.not (Sum.inr true) = Sum.inr false := by
  rfl

end Lemmatheca.Entry.SumTypesAndCaseAnalysis
