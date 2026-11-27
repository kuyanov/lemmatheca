import Lemmatheca.ExistentialTypePackagesInSystemF.Basic
import Lemmatheca.ChurchBooleansInSystemF.Basic
import Lemmatheca.ChurchPairsInSystemF.Basic
import Lemmatheca.ExplicitlyTypedSystemFTermsAndTyping.Examples
import Lemmatheca.TypeRenamingInSystemFTerms.Examples

namespace Lemmatheca.Entry.ExistentialTypePackagesInSystemF

open Lemmatheca.TypeTheory.SystemF

def stateFamily : Ty := .pair (.var 0) (.arr (.var 0) Examples.B)

def boolObserver : Raw := .lam Examples.B (.var 0)

def statePayload : Raw :=
  .pair Examples.B (.arr Examples.B Examples.B) Raw.churchTrue boolObserver

def statePackage : Raw := .pack stateFamily Examples.B statePayload

def observationBranch : Raw :=
  .app (.snd (.var 0) (.arr (.var 0) Examples.B) (.var 0))
    (.fst (.var 0) (.arr (.var 0) Examples.B) (.var 0))

def observationProgram : Raw :=
  .unpack stateFamily Examples.B statePackage observationBranch

/-- The actual illustrative identity is reused, rather than copied or aliased. -/
theorem polyId_not_packageClient (n : Nat) (Γ : Ctx) (R : Ty) :
    ¬ HasType n Γ Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId
      (Ty.packageClient (.var 0) R) := by
  intro h
  have hi := Lemmatheca.Entry.ExplicitlyTypedSystemFTermsAndTyping.polyId_typed h.contextWF
  have heq := h.unique hi
  exact Ty.weaken_ne_var_zero R (Ty.arr.inj (Ty.all.inj heq)).2

theorem payload_not_fixed_result (n : Nat) (Γ : Ctx) (R : Ty) :
    ¬ HasType (n + 1) (.var 0 :: Γ.map Ty.weaken) (.var 0) (Ty.weaken R) := by
  intro h
  have hv : HasType (n + 1) (.var 0 :: Γ.map Ty.weaken) (.var 0) (.var 0) :=
    HasType.var h.contextWF rfl
  exact Ty.weaken_ne_var_zero R (h.unique hv)

theorem stateFamily_opening :
    Ty.subst0 stateFamily Examples.B = Ty.pair Examples.B (.arr Examples.B Examples.B) := by
  rfl

theorem observationBranch_typed :
    HasType 1 [stateFamily] observationBranch Examples.B := by
  have hB : Scoped 1 Examples.B := Examples.B_closed.mono (by decide)
  have hP : Scoped 1 stateFamily :=
    (Ty.pair_scoped_iff 1 (.var 0) (.arr (.var 0) Examples.B)).mpr
      ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0, hB⟩
  have hp : HasType 1 [stateFamily] (.var 0) stateFamily :=
    HasType.var ⟨hP, trivial⟩ rfl
  exact HasType.app (HasType.snd hp) (HasType.fst hp)

theorem observationProgram_typed :
    HasType 0 [] observationProgram Examples.B := by
  have hB : Scoped 0 Examples.B := Examples.B_closed
  have hd : HasType 0 [] boolObserver (.arr Examples.B Examples.B) :=
    HasType.lam hB (HasType.var ⟨hB, trivial⟩ rfl)
  have hq : HasType 0 [] statePayload (Ty.subst0 stateFamily Examples.B) := by
    rw [stateFamily_opening]
    exact HasType.pair (HasType.churchTrue trivial) hd
  have hP : Scoped 1 stateFamily := observationBranch_typed.contextWF.1
  have hp : HasType 0 [] statePackage (Ty.existential stateFamily) :=
    HasType.pack trivial hP hB hq
  exact HasType.unpack trivial hP hB hp observationBranch_typed

/-- Opening the exact branch transforms annotations before replacing its payload. -/
theorem observationBranch_opening :
    Raw.subst0 (Raw.typeSubst0 observationBranch Examples.B) statePayload =
      .app (Raw.snd Examples.B (.arr Examples.B Examples.B) statePayload)
        (Raw.fst Examples.B (.arr Examples.B Examples.B) statePayload) := by
  rfl

theorem observationProgram_reduces :
    Relation.ReflTransGen Beta observationProgram Raw.churchTrue := by
  have hpack := Beta.unpack_pack stateFamily Examples.B Examples.B statePayload observationBranch
  rw [observationBranch_opening] at hpack
  have hs := Beta.snd_pair Examples.B (.arr Examples.B Examples.B)
    Raw.churchTrue boolObserver
  have hl := Relation.ReflTransGen.lift
    (fun f => Raw.app f (Raw.fst Examples.B (.arr Examples.B Examples.B) statePayload))
    (fun _ _ h => Beta.appL h) _ _ hs
  have hid : Beta
      (.app boolObserver (Raw.fst Examples.B (.arr Examples.B Examples.B) statePayload))
      (Raw.fst Examples.B (.arr Examples.B Examples.B) statePayload) := Beta.termBeta
  exact ((hpack.trans hl).tail hid).trans
    (Beta.fst_pair Examples.B (.arr Examples.B Examples.B) Raw.churchTrue boolObserver)

/-- The existing open annotated identity is the precise supplied counterexample. -/
theorem unadjusted_openings_differ :
    Raw.typeSubst0 (Raw.subst0 (.var 0)
      Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity) Examples.B ≠
      Raw.subst0 (Raw.typeSubst0 (.var 0) Examples.B)
        Lemmatheca.Entry.TypeRenamingInSystemFTerms.openIdentity := by
  decide

end Lemmatheca.Entry.ExistentialTypePackagesInSystemF
