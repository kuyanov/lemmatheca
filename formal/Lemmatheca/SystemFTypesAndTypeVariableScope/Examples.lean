import Lemmatheca.SystemFTypesAndTypeVariableScope.Basic

namespace Lemmatheca.TypeTheory.SystemF.Examples

/-- The exact tree explained by the two-binder diagram. -/
def twoBinders : Ty := .all (.all (.arr (.var 1) (.var 0)))

def I : Ty := .all (.arr (.var 0) (.var 0))

def K : Ty := .all (.all (.arr (.var 1) (.arr (.var 0) (.var 1))))

def O : Ty := .all (.arr (.var 0) (.var 1))

def Q : Ty := .all (.var 3)

def E : Ty := .all (.var 0)

theorem twoBinders_closed : Closed twoBinders := by
  simp [Closed, Scoped, twoBinders]

theorem twoBinders_distinct : twoBinders ≠ .all (.all (.arr (.var 0) (.var 0))) := by
  simp [twoBinders]

theorem I_closed : Closed I := by
  simp [Closed, Scoped, I]

theorem K_closed : Closed K := by
  simp [Closed, Scoped, K]

theorem O_scoped : Scoped 1 O := by
  simp [Scoped, O]

theorem O_not_closed : ¬ Closed O := by
  simp [Closed, Scoped, O]

theorem I_size : I.size = 4 := by
  rfl

theorem B_size : B.size = 6 := by
  rfl

theorem K_size : K.size = 7 := by
  rfl

theorem Q_scopeBound : Q.scopeBound = 3 := by
  rfl

theorem Q_not_scoped_one : ¬ Scoped 1 Q := by
  simp [Scoped, Q]

theorem Q_not_scoped_two : ¬ Scoped 2 Q := by
  simp [Scoped, Q]

theorem Q_scoped_three : Scoped 3 Q := by
  simp [Scoped, Q]

theorem Q_scoped_iff (n : Nat) : Scoped n Q ↔ 3 ≤ n := by
  simp only [Q, Scoped]
  omega

theorem E_scopeBound : E.scopeBound = 0 := by
  rfl

theorem E_closed : Closed E := by
  simp [Closed, Scoped, E]

theorem E_test_accepts : scopedTest 0 E = true := by
  rfl

end Lemmatheca.TypeTheory.SystemF.Examples
