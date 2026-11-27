import Lemmatheca.TypeRenamingAndWeakeningInSystemF.Basic

/-! Simultaneous capture-avoiding substitution on the shared System F types. -/
namespace Lemmatheca.TypeTheory.SystemF

open STLC (Ren liftRen)

namespace Ty

abbrev Sub := Nat → Ty

/-- Only images of available source positions must have the target scope. -/
def SubScoped (n m : Nat) (σ : Sub) : Prop :=
  ∀ i, i < n → Scoped m (σ i)

def liftSub (σ : Sub) : Sub
  | 0 => .var 0
  | i + 1 => weaken (σ i)

def subst (σ : Sub) : Ty → Ty
  | .var i => σ i
  | .arr A B => .arr (subst σ A) (subst σ B)
  | .all A => .all (subst (liftSub σ) A)

def renSub (ρ : Ren) : Sub := fun i => .var (ρ i)

def compSub (τ σ : Sub) : Sub := fun i => subst τ (σ i)

def singleSub (U : Ty) : Sub
  | 0 => U
  | i + 1 => .var i

/-- The body is the first argument; the supplied type is the second. -/
def subst0 (A U : Ty) : Ty := subst (singleSub U) A

namespace SubScoped

theorem zero (m : Nat) (σ : Sub) : SubScoped 0 m σ := by
  intro i hi
  exact (Nat.not_lt_zero i hi).elim

theorem identity (n : Nat) : SubScoped n n Ty.var := by
  intro i hi
  exact hi

theorem renSub {n m : Nat} {ρ : Ren} (hρ : Bounded n m ρ) :
    SubScoped n m (Ty.renSub ρ) := by
  intro i hi
  exact hρ i hi

theorem lift {n m : Nat} {σ : Sub} (hσ : SubScoped n m σ) :
    SubScoped (n + 1) (m + 1) (liftSub σ) := by
  intro i hi
  cases i with
  | zero => exact Nat.zero_lt_succ m
  | succ i =>
    exact (scoped_weaken_iff m (σ i)).mpr (hσ i (Nat.lt_of_succ_lt_succ hi))

end SubScoped

theorem subst_congr_scoped {n : Nat} {A : Ty} {σ τ : Sub}
    (hA : Scoped n A) (hστ : ∀ i, i < n → σ i = τ i) :
    subst σ A = subst τ A := by
  induction A generalizing n σ τ with
  | var i => exact hστ i hA
  | arr A B ihA ihB => exact congrArg₂ Ty.arr (ihA hA.1 hστ) (ihB hA.2 hστ)
  | all A ih =>
    apply congrArg Ty.all
    apply ih hA
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg weaken (hστ i (Nat.lt_of_succ_lt_succ hi))

theorem subst_congr {σ τ : Sub} (hστ : ∀ i, σ i = τ i) (A : Ty) :
    subst σ A = subst τ A := by
  exact subst_congr_scoped (Scoped.at_scopeBound A) (fun i _ => hστ i)

theorem liftSub_map_rename (ρ : Ren) (σ : Sub) :
    liftSub (fun i => rename ρ (σ i)) =
      fun i => rename (liftRen ρ) (liftSub σ i) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (rename_weaken ρ (σ i)).symm

theorem liftSub_precomp (σ : Sub) (ρ : Ren) :
    liftSub (σ ∘ ρ) = liftSub σ ∘ liftRen ρ := by
  funext i
  cases i <;> rfl

theorem liftSub_renSub (ρ : Ren) :
    liftSub (renSub ρ) = renSub (liftRen ρ) := by
  funext i
  cases i <;> rfl

theorem liftSub_id : liftSub Ty.var = Ty.var := by
  funext i
  cases i <;> rfl

theorem rename_subst (ρ : Ren) (σ : Sub) (A : Ty) :
    rename ρ (subst σ A) = subst (fun i => rename ρ (σ i)) A := by
  induction A generalizing ρ σ with
  | var i => rfl
  | arr A B ihA ihB => simp only [subst, rename, ihA, ihB]
  | all A ih => simp only [subst, rename, ih, liftSub_map_rename]

theorem subst_rename (σ : Sub) (ρ : Ren) (A : Ty) :
    subst σ (rename ρ A) = subst (σ ∘ ρ) A := by
  induction A generalizing σ ρ with
  | var i => rfl
  | arr A B ihA ihB => simp only [subst, rename, ihA, ihB]
  | all A ih => simp only [subst, rename, ih, liftSub_precomp]

theorem subst_renSub (ρ : Ren) (A : Ty) :
    subst (renSub ρ) A = rename ρ A := by
  induction A generalizing ρ with
  | var i => rfl
  | arr A B ihA ihB => simp only [subst, rename, ihA, ihB]
  | all A ih => simp only [subst, rename, liftSub_renSub, ih]

theorem subst_lift_weaken (σ : Sub) (A : Ty) :
    subst (liftSub σ) (weaken A) = weaken (subst σ A) := by
  unfold weaken
  rw [subst_rename, rename_subst]
  rfl

theorem subst_id (A : Ty) : subst Ty.var A = A := by
  change subst (renSub id) A = A
  rw [subst_renSub, rename_id]

theorem subst_closed {A : Ty} (hA : Closed A) (σ : Sub) :
    subst σ A = A := by
  have h : subst σ A = subst Ty.var A :=
    subst_congr_scoped hA (by intro i hi; exact (Nat.not_lt_zero i hi).elim)
  exact h.trans (subst_id A)

theorem liftSub_comp (τ σ : Sub) :
    liftSub (compSub τ σ) = compSub (liftSub τ) (liftSub σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (subst_lift_weaken τ (σ i)).symm

theorem subst_comp (τ σ : Sub) (A : Ty) :
    subst τ (subst σ A) = subst (compSub τ σ) A := by
  induction A generalizing τ σ with
  | var i => rfl
  | arr A B ihA ihB => simp only [subst, ihA, ihB]
  | all A ih => simp only [subst, ih, liftSub_comp]

theorem compSub_id_left (σ : Sub) : compSub Ty.var σ = σ := by
  funext i
  exact subst_id (σ i)

theorem compSub_id_right (σ : Sub) : compSub σ Ty.var = σ := by
  rfl

theorem compSub_assoc (υ τ σ : Sub) :
    compSub υ (compSub τ σ) = compSub (compSub υ τ) σ := by
  funext i
  exact subst_comp υ τ (σ i)

theorem singleSub_scoped {n : Nat} {U : Ty} (hU : Scoped n U) :
    SubScoped (n + 1) n (singleSub U) := by
  intro i hi
  cases i with
  | zero => exact hU
  | succ i => exact Nat.lt_of_succ_lt_succ hi

theorem subst0_scoped {n : Nat} {A U : Ty}
    (hA : Scoped (n + 1) A) (hU : Scoped n U) :
    Scoped n (subst0 A U) := by
  have preserve {r m : Nat} {B : Ty} {σ : Sub}
      (hB : Scoped r B) (hσ : SubScoped r m σ) : Scoped m (subst σ B) := by
    induction B generalizing r m σ with
    | var i => exact hσ i hB
    | arr B C ihB ihC => exact ⟨ihB hB.1 hσ, ihC hB.2 hσ⟩
    | all B ih => exact ih hB hσ.lift
  exact preserve hA (singleSub_scoped hU)

theorem subst0_weaken (A U : Ty) : subst0 (weaken A) U = A := by
  unfold subst0 weaken
  rw [subst_rename]
  change subst Ty.var A = A
  exact subst_id A

theorem rename_subst0 (ρ : Ren) (A U : Ty) :
    rename ρ (subst0 A U) =
      subst0 (rename (liftRen ρ) A) (rename ρ U) := by
  unfold subst0
  rw [rename_subst, subst_rename]
  apply subst_congr
  intro i
  cases i <;> rfl

theorem subst_subst0 (σ : Sub) (A U : Ty) :
    subst σ (subst0 A U) =
      subst0 (subst (liftSub σ) A) (subst σ U) := by
  unfold subst0
  rw [subst_comp, subst_comp]
  apply subst_congr
  intro i
  cases i with
  | zero => rfl
  | succ i => exact (subst0_weaken (σ i) (subst σ U)).symm

end Ty

namespace Scoped

theorem subst {n m : Nat} {A : Ty} {σ : Ty.Sub}
    (hA : Scoped n A) (hσ : Ty.SubScoped n m σ) :
    Scoped m (Ty.subst σ A) := by
  induction A generalizing n m σ with
  | var i => exact hσ i hA
  | arr A B ihA ihB => exact ⟨ihA hA.1 hσ, ihB hA.2 hσ⟩
  | all A ih => exact ih hA hσ.lift

end Scoped

namespace Ty.SubScoped

theorem comp {n m k : Nat} {σ τ : Ty.Sub}
    (hτ : Ty.SubScoped m k τ) (hσ : Ty.SubScoped n m σ) :
    Ty.SubScoped n k (Ty.compSub τ σ) := by
  intro i hi
  exact Scoped.subst (hσ i hi) hτ

end Ty.SubScoped

end Lemmatheca.TypeTheory.SystemF
