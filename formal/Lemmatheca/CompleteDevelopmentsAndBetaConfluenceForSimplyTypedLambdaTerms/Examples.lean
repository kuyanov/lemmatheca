import Lemmatheca.CompleteDevelopmentsAndBetaConfluenceForSimplyTypedLambdaTerms.Confluence
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.Entry.CompleteDevelopmentsAndBetaConfluenceForSimplyTypedLambdaTerms

open Lemmatheca.TypeTheory.STLC

def exposedFunction (A : Ty) : Raw :=
  .app (identityTerm (.arrow A A)) (identityTerm A)

def exposedTerm (A : Ty) : Raw := .app (exposedFunction A) (.var 0)

theorem identity_development (A : Ty) :
    completeDev (identityTerm A) = identityTerm A := by
  rfl

theorem exposed_calculations (A : Ty) :
    completeDev (exposedFunction A) = identityTerm A ∧
    completeDev (exposedTerm A) = .app (identityTerm A) (.var 0) ∧
    completeDev (completeDev (exposedTerm A)) = .var 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem exposed_typing (A : Ty) :
    HasType [A] (exposedFunction A) (.arrow A A) ∧
    HasType [A] (exposedTerm A) A := by
  have hf : HasType [A] (exposedFunction A) (.arrow A A) :=
    HasType.app (identity_typed [A] (.arrow A A)) (identity_typed [A] A)
  exact ⟨hf, HasType.app hf (HasType.var rfl)⟩

theorem exposed_beta_steps (A : Ty) :
    Beta (exposedTerm A) (.app (identityTerm A) (.var 0)) ∧
    Beta (.app (identityTerm A) (.var 0)) (.var 0) := by
  exact ⟨Beta.appLeft (.var 0) (Beta.identity (.arrow A A) (identityTerm A)),
    Beta.identity A (.var 0)⟩

theorem exposed_development_not_normal (A : Ty) :
    ¬ BetaNormal (completeDev (exposedTerm A)) := by
  intro h
  rw [(exposed_calculations A).2.1] at h
  exact h _ (exposed_beta_steps A).2

theorem distinct_variables_not_convertible : ¬ BetaConv (.var 0) (.var 1) := by
  intro h
  have heq := (betaNormal_conv_iff_eq (BetaNormal.var 0) (BetaNormal.var 1)).mp h
  cases heq

theorem exposed_normal_reduct (A : Ty) {n : Raw}
    (h : BetaSteps (exposedTerm A) n) (hn : BetaNormal n) : n = .var 0 := by
  have hzero : BetaSteps (exposedTerm A) (.var 0) :=
    (Relation.ReflTransGen.single (exposed_beta_steps A).1).tail (exposed_beta_steps A).2
  exact beta_normal_unique h hzero hn (BetaNormal.var 0)

theorem exposed_normal_convertible (A : Ty) {n : Raw}
    (h : BetaConv (exposedTerm A) n) (hn : BetaNormal n) : n = .var 0 := by
  exact exposed_normal_reduct A ((betaConv_normal_iff_steps hn).mp h) hn

end Lemmatheca.Entry.CompleteDevelopmentsAndBetaConfluenceForSimplyTypedLambdaTerms
