import Lemmatheca.PolymorphicChurchNumeralsInSystemF.Basic
import Lemmatheca.ChurchBooleansInSystemF.Basic

namespace Lemmatheca.Entry.PolymorphicChurchNumeralsInSystemF

open TypeTheory.SystemF

/-- Without shifting the supplied outside step, index one has the atomic base type. -/
theorem unshiftedStep_untypable (A : Ty) :
    ¬ HasType 1 [.var 0, .arr (.var 0) (.var 0)]
      (.lam (.var 0) (.app (.var 1) (.app (.var 1) (.var 0)))) A := by
  intro h
  cases h with
  | lam _ hb =>
    cases hb with
    | app hf _ =>
      cases hf with
      | var _ hi => cases hi

end Lemmatheca.Entry.PolymorphicChurchNumeralsInSystemF
