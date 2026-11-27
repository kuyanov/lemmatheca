import Lemmatheca.BidirectionalElaborationForSimplyTypedLambdaTerms.Elaboration

/-! Concrete successes and failures of the two source modes. -/
namespace Lemmatheca.TypeTheory.STLC.Bidirectional

def identitySource : Chk := .lam (.emb (.var 0))

theorem check_identity (Γ : Ctx) (A : Ty) :
    check Γ identitySource (.arrow A A) = some (.lam A (.var 0)) := by
  simp [identitySource, check, synth]

theorem synth_identity (Γ : Ctx) (A : Ty) :
    synth Γ (.ann identitySource (.arrow A A)) =
      some (.arrow A A, .lam A (.var 0)) := by
  simp [synth, check_identity]

theorem synth_identity_application (Γ : Ctx) (A : Ty) :
    synth Γ (.app (.ann identitySource (.arrow (.arrow A A) (.arrow A A)))
      identitySource) =
      some (.arrow A A, .app (.lam (.arrow A A) (.var 0)) (.lam A (.var 0))) := by
  simp [synth, check_identity]

theorem check_identity_atom (Γ : Ctx) (i : Nat) :
    check Γ identitySource (.atom i) = none := by
  rfl

theorem check_identity_mismatch (Γ : Ctx) (A B : Ty) (h : A ≠ B) :
    check Γ identitySource (.arrow A B) = none := by
  simp [identitySource, check, synth, h]

theorem synth_missing_variable : synth [] (.var 0) = none := by
  rfl

theorem synth_bad_domain :
    synth [] (.app (.ann identitySource (.arrow (.atom 0) (.atom 0)))
      identitySource) = none := by
  simp [synth, check_identity, check_identity_atom]

theorem identity_erasure_same (A B : Ty) :
    eraseRaw (.lam A (.var 0)) = eraseRaw (.lam B (.var 0)) := by
  rfl

theorem no_source_only_identity_output (Γ : Ctx) :
    ¬ ∃ r : Raw, ∀ A t, check Γ identitySource A = some t → r = t := by
  rintro ⟨r, hr⟩
  have hp := hr (.arrow (.atom 0) (.atom 0)) _ (check_identity Γ (.atom 0))
  have hq := hr (.arrow (.atom 1) (.atom 1)) _ (check_identity Γ (.atom 1))
  have hraw := hp.symm.trans hq
  cases hraw

theorem check_outer_variable (A B : Ty) :
    check [B] (.lam (.emb (.var 1))) (.arrow A B) = some (.lam A (.var 1)) := by
  simp [check, synth]

theorem check_outer_variable_empty (A B : Ty) :
    check [] (.lam (.emb (.var 1))) (.arrow A B) = none := by
  rfl

theorem synth_ascribed_function :
    synth [.atom 0] (.app (.ann identitySource (.arrow (.atom 0) (.atom 0)))
      (.emb (.var 0))) = some (.atom 0, .app (.lam (.atom 0) (.var 0)) (.var 0)) := by
  simp [synth, check, check_identity]

end Lemmatheca.TypeTheory.STLC.Bidirectional
