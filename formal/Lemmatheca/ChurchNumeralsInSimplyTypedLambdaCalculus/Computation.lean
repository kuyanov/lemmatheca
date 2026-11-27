import Lemmatheca.ChurchNumeralsInSimplyTypedLambdaCalculus.Numerals

namespace Lemmatheca.TypeTheory.STLC.Church

theorem numeral_application (A : Ty) (n : Nat) (f x : Raw) :
    BetaSteps (.app (.app (numeral A n) f) x) (iterateRaw f x n) := by
  have h₁ : Beta (.app (numeral A n) f)
      (.lam A (iterateRaw (weaken f) (.var 0) n)) := by
    simpa only [numeral, subst0, subst, subst_iterateRaw, liftSub, singleSub] using
      Beta.beta (.arrow A A) (.lam A (iterateRaw (.var 1) (.var 0) n)) f
  have hsub : subst0 (iterateRaw (weaken f) (.var 0) n) x = iterateRaw f x n := by
    unfold subst0
    rw [subst_iterateRaw]
    change iterateRaw (subst0 (weaken f) x) x n = _
    rw [subst0_weaken]
  have h₂ := Beta.beta A (iterateRaw (weaken f) (.var 0) n) x
  rw [hsub] at h₂
  exact (Relation.ReflTransGen.single (Beta.appLeft x h₁)).trans
    (Relation.ReflTransGen.single h₂)

theorem successor_computation (A : Ty) (n : Nat) :
    BetaSteps (.app (successor A) (numeral A n)) (numeral A (n + 1)) := by
  have hroot : Beta (.app (successor A) (numeral A n))
      (.lam (.arrow A A) (.lam A
        (.app (.var 1) (.app (.app (numeral A n) (.var 1)) (.var 0))))) := by
    simpa only [successor, subst0, subst, liftSub, singleSub, weaken, rename_numeral, rename] using
      Beta.beta (numeralTy A) (.lam (.arrow A A) (.lam A
        (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0))))) (numeral A n)
  have hb := Relation.ReflTransGen.lift (Raw.app (.var 1))
    (fun _ _ h => Beta.appRight (.var 1) h) _ _ (numeral_application A n (.var 1) (.var 0))
  have hl := Relation.ReflTransGen.lift (Raw.lam A)
    (fun _ _ h => Beta.lam A h) _ _ hb
  have hll := Relation.ReflTransGen.lift (Raw.lam (.arrow A A))
    (fun _ _ h => Beta.lam (.arrow A A) h) _ _ hl
  exact (Relation.ReflTransGen.single hroot).trans hll

theorem addition_computation (A : Ty) (m n : Nat) :
    BetaSteps (.app (.app (addition A) (numeral A m)) (numeral A n)) (numeral A (m + n)) := by
  let mid : Raw := .lam (numeralTy A) (.lam (.arrow A A) (.lam A
    (.app (.app (numeral A m) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0)))))
  have h₁ : Beta (.app (addition A) (numeral A m)) mid := by
    simpa only [addition, mid, subst0, subst, liftSub, singleSub, weaken, rename_numeral, rename] using
      Beta.beta (numeralTy A) (.lam (numeralTy A) (.lam (.arrow A A) (.lam A
        (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0)))))) (numeral A m)
  have h₂ : Beta (.app mid (numeral A n))
      (.lam (.arrow A A) (.lam A
        (.app (.app (numeral A m) (.var 1)) (.app (.app (numeral A n) (.var 1)) (.var 0))))) := by
    simpa only [mid, subst0, subst, subst_numeral, liftSub, singleSub, weaken, rename_numeral, rename] using
      Beta.beta (numeralTy A) (.lam (.arrow A A) (.lam A
        (.app (.app (numeral A m) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))) (numeral A n)
  have hi := Relation.ReflTransGen.lift (Raw.app (.app (numeral A m) (.var 1)))
    (fun _ _ h => Beta.appRight (.app (numeral A m) (.var 1)) h) _ _
    (numeral_application A n (.var 1) (.var 0))
  have ho := numeral_application A m (.var 1) (iterateRaw (.var 1) (.var 0) n)
  rw [iterateRaw_add] at ho
  have hb := hi.trans ho
  have hl := Relation.ReflTransGen.lift (Raw.lam A) (fun _ _ h => Beta.lam A h) _ _ hb
  have hll := Relation.ReflTransGen.lift (Raw.lam (.arrow A A))
    (fun _ _ h => Beta.lam (.arrow A A) h) _ _ hl
  exact ((Relation.ReflTransGen.single (Beta.appLeft (numeral A n) h₁)).tail h₂).trans hll

theorem iterated_numeral_step (A : Ty) (m n : Nat) (f x : Raw) :
    BetaSteps (iterateRaw (.app (numeral A n) f) x m) (iterateRaw f x (m * n)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact .refl
  | succ m ih =>
    have h₁ := Relation.ReflTransGen.lift (Raw.app (.app (numeral A n) f))
      (fun _ _ h => Beta.appRight (.app (numeral A n) f) h) _ _ ih
    have h₂ := numeral_application A n f (iterateRaw f x (m * n))
    rw [iterateRaw_add] at h₂
    have hcount : n + m * n = (m + 1) * n :=
      (Nat.add_comm n (m * n)).trans (Nat.succ_mul m n).symm
    rw [hcount] at h₂
    exact h₁.trans h₂

theorem multiplication_computation (A : Ty) (m n : Nat) :
    BetaSteps (.app (.app (multiplication A) (numeral A m)) (numeral A n))
      (numeral A (m * n)) := by
  let mid : Raw := .lam (numeralTy A) (.lam (.arrow A A) (.lam A
    (.app (.app (numeral A m) (.app (.var 2) (.var 1))) (.var 0))))
  have h₁ : Beta (.app (multiplication A) (numeral A m)) mid := by
    simpa only [multiplication, mid, subst0, subst, liftSub, singleSub, weaken, rename_numeral, rename] using
      Beta.beta (numeralTy A) (.lam (numeralTy A) (.lam (.arrow A A) (.lam A
        (.app (.app (.var 3) (.app (.var 2) (.var 1))) (.var 0))))) (numeral A m)
  have h₂ : Beta (.app mid (numeral A n))
      (.lam (.arrow A A) (.lam A
        (.app (.app (numeral A m) (.app (numeral A n) (.var 1))) (.var 0)))) := by
    simpa only [mid, subst0, subst, subst_numeral, liftSub, singleSub, weaken, rename_numeral, rename] using
      Beta.beta (numeralTy A) (.lam (.arrow A A) (.lam A
        (.app (.app (numeral A m) (.app (.var 2) (.var 1))) (.var 0)))) (numeral A n)
  have hb := (numeral_application A m (.app (numeral A n) (.var 1)) (.var 0)).trans
    (iterated_numeral_step A m n (.var 1) (.var 0))
  have hl := Relation.ReflTransGen.lift (Raw.lam A) (fun _ _ h => Beta.lam A h) _ _ hb
  have hll := Relation.ReflTransGen.lift (Raw.lam (.arrow A A))
    (fun _ _ h => Beta.lam (.arrow A A) h) _ _ hl
  exact ((Relation.ReflTransGen.single (Beta.appLeft (numeral A n) h₁)).tail h₂).trans hll

end Lemmatheca.TypeTheory.STLC.Church
