import Lemmatheca.ParallelBetaReductionForSimplyTypedLambdaTerms.Parallel

namespace Lemmatheca.TypeTheory.STLC.ParallelExamples

theorem distinct_parallel_targets (A : Ty) :
    let i : Raw := .lam A (.var 0)
    let e : Raw := .app (.lam (.arrow A A) (.var 0)) i
    HasType [] i (.arrow A A) ∧ Closed i ∧
      HasType [] e (.arrow A A) ∧ Closed e ∧
      Parallel e e ∧ Parallel e i ∧ e ≠ i ∧
      ParallelSub (singleSub e) (singleSub i) := by
  dsimp only
  have hi : HasType [] (.lam A (.var 0)) (.arrow A A) :=
    HasType.lam (HasType.var (Lookup.zero [] A))
  have he : HasType [] (.app (.lam (.arrow A A) (.var 0)) (.lam A (.var 0)))
      (.arrow A A) :=
    HasType.app (HasType.lam (HasType.var (Lookup.zero [] (.arrow A A)))) hi
  have hp : Parallel (.app (.lam (.arrow A A) (.var 0)) (.lam A (.var 0)))
      (.lam A (.var 0)) :=
    Parallel.beta (.arrow A A) (Parallel.var 0) (Parallel.refl _)
  refine ⟨hi, hi.closed, he, he.closed, Parallel.refl _, hp, ?_, ParallelSub.single hp⟩
  intro h
  cases h

theorem unrelated_images :
    ¬ Parallel (subst (fun _ => .var 0) (.var 0))
      (subst (fun _ => .var 1) (.var 0)) := by
  intro h
  have heq := (Parallel.var_iff 0 (.var 1)).mp h
  cases heq

end Lemmatheca.TypeTheory.STLC.ParallelExamples
