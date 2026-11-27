import Lemmatheca.TypeCheckingExplicitlyTypedSystemF.Basic
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples

namespace Lemmatheca.Entry.TypeCheckingExplicitlyTypedSystemF

open Lemmatheca.TypeTheory.SystemF
open Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping

theorem infer_polyId {n : Nat} {Γ : Ctx} (hΓ : WF n Γ) :
    infer n Γ polyId = some Examples.I := by
  exact infer_complete (polyId_typed hΓ)

theorem infer_polyId_instance {n : Nat} {Γ : Ctx} {U : Ty}
    (hΓ : WF n Γ) (hU : Scoped n U) :
    infer n Γ (.typeApp polyId U) = some (.arr U U) := by
  exact infer_complete (polyId_instance hΓ hU)

theorem infer_open_instance :
    infer 1 [] (.typeApp polyId (.var 0)) = some (.arr (.var 0) (.var 0)) := by
  rfl

theorem infer_universal_instance :
    infer 0 [] (.typeApp polyId Examples.I) = some (.arr Examples.I Examples.I) := by
  rfl

theorem infer_universal_application :
    infer 0 [] (.app (.typeApp polyId Examples.I) polyId) = some Examples.I := by
  rfl

theorem infer_missing_variable : infer 0 [] (.var 0) = none := by
  rfl

theorem infer_universal_as_function : infer 0 [] (.app polyId polyId) = none := by
  rfl

theorem infer_variable_as_universal :
    infer 1 [.var 0] (.typeApp (.var 0) Examples.I) = none := by
  rfl

theorem infer_arrow_as_universal :
    infer 0 [] (.typeApp (.lam Examples.I (.var 0)) Examples.I) = none := by
  rfl

theorem infer_wrong_domain :
    infer 0 [] (.app (.typeApp polyId Examples.I) (.typeApp polyId Examples.I)) = none := by
  rfl

theorem infer_unused_bad_context : infer 0 [.var 0] polyId = none := by
  rfl

theorem infer_unused_bad_annotation :
    infer 0 [] (.lam (.var 0) polyId) = none := by
  rfl

theorem infer_ignored_head :
    infer 0 [] ignoredArgumentHead = some (.all Examples.I) := by
  rfl

theorem infer_ignored_bad_argument :
    infer 0 [] (.typeApp ignoredArgumentHead (.var 0)) = none := by
  rfl

theorem infer_ignored_good_argument :
    infer 0 [] (.typeApp ignoredArgumentHead Examples.I) = some Examples.I := by
  rfl

theorem infer_ambient_type_binder :
    infer 1 [.var 0] (.typeLam (.var 0)) = some (.all (.var 1)) := by
  rfl

theorem infer_type_binder_without_term_assumption :
    infer 0 [] (.typeLam (.var 0)) = none := by
  rfl

theorem infer_unused_good_context : infer 0 [Examples.I] polyId = some Examples.I := by
  rfl

theorem check_polyId_expected : check 0 [] polyId Examples.I = true := by
  rfl

theorem check_polyId_mismatch :
    check 0 [] polyId (.arr Examples.I Examples.I) = false := by
  rfl

theorem check_polyId_bad_expected : check 0 [] polyId (.var 0) = false := by
  rfl

end Lemmatheca.Entry.TypeCheckingExplicitlyTypedSystemF
