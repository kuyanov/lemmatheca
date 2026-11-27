import Lemmatheca.EmbeddingSimplyTypedLambdaTermsIntoSystemF.Basic
import Lemmatheca.SimplyTypedLambdaTermsAndTyping.Examples

namespace Lemmatheca.Entry.EmbeddingSimplyTypedLambdaTermsIntoSystemF

open Lemmatheca.TypeTheory
open SystemF
open SystemF.STLCEmbedding

/-- The symbolic identity has no outer term position but retains type position i. -/
theorem identity_scoped_iff (n i : Nat) :
    RawScoped n 0 (embed (STLC.identityTerm (.atom i))) ↔ i < n := by
  simp [embed, embedTy, STLC.identityTerm, RawScoped, Scoped]

theorem identity_typing_iff (n i : Nat) :
    HasType n [] (embed (STLC.identityTerm (.atom i))) (.arr (.var i) (.var i)) ↔
      i < n := by
  constructor
  · intro h
    exact (identity_scoped_iff n i).mp h.toRawScoped
  · intro hi
    exact HasType.lam hi (HasType.var ⟨hi, trivial⟩ rfl)

theorem identity_result_not_closed (i : Nat) :
    ¬ Closed (embedTy (.arrow (.atom i) (.atom i))) := by
  simp [Closed, Scoped, embedTy]

def boundContext : STLC.Ctx := [.atom 2]

def boundTerm : STLC.Raw := .lam (.atom 5) (.var 1)

def badIndexTerm : STLC.Raw := .lam (.atom 5) (.var 100)

/-- Its root opening returns the already specified boundTerm. -/
def openRedex : STLC.Raw := .app (.lam (.atom 2) boundTerm) (.var 0)

theorem bound_values :
    contextBound boundContext = 3 ∧
    annotationBound boundTerm = 6 ∧
    annotationBound badIndexTerm = 6 ∧
    max (contextBound boundContext) (annotationBound openRedex) = 6 := by
  decide

theorem boundTerm_typed :
    STLC.HasType boundContext boundTerm (.arrow (.atom 5) (.atom 2)) := by
  exact STLC.HasType.lam (STLC.HasType.var rfl)

theorem boundTerm_scope : STLC.Scoped 1 boundTerm ∧ ¬ STLC.Closed boundTerm := by
  simp [boundTerm, STLC.Scoped, STLC.Closed]

theorem badIndex_not_scoped : ¬ STLC.Scoped 1 badIndexTerm := by
  simp [badIndexTerm, STLC.Scoped]

theorem openRedex_typed :
    STLC.HasType boundContext openRedex (.arrow (.atom 5) (.atom 2)) := by
  exact STLC.HasType.app
    (STLC.HasType.lam (STLC.HasType.lam (STLC.HasType.var rfl)))
    (STLC.HasType.var rfl)

end Lemmatheca.Entry.EmbeddingSimplyTypedLambdaTermsIntoSystemF
