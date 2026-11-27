import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Semantics

/-! Actual typed proof-data substitution and its environment interpretation. -/

universe u

namespace Lemmatheca.TypeTheory.STLC.Semantics.Substitution

open Implicational

def renameData {Γ Δ : Ctx} {r : Ren} (hr : RenRespects Γ Δ r) {A : Ty} :
    Deduction Γ A → Deduction Δ A
  | .hyp i hi => .hyp (r i) (hr hi)
  | .intro b => .intro (renameData (hr.lift _) b)
  | .elim f a => .elim (renameData hr f) (renameData hr a)

def weakenData {Γ : Ctx} {A : Ty} (B : Ty) (d : Deduction Γ A) :
    Deduction (B :: Γ) A := renameData (succ_respects Γ B) d

theorem renameData_readback {Γ Δ : Ctx} {r : Ren} (hr : RenRespects Γ Δ r)
    {A : Ty} (d : Deduction Γ A) : readback (renameData hr d) = rename r (readback d) := by
  induction d generalizing Δ r with
  | hyp i hi => rfl
  | @intro Γ A B b ih =>
    exact congrArg (Raw.lam A) (ih (hr.lift A))
  | elim f a ihf iha =>
    exact congrArg₂ Raw.app (ihf hr) (iha hr)

def pullEnv {M : Nat → Type u} {Γ Δ : Ctx} {r : Ren}
    (hr : RenRespects Γ Δ r) (η : Env M Δ) : Env M Γ :=
  fun {_i _A} hi => η (hr hi)

theorem pullEnv_lift {M : Nat → Type u} {Γ Δ : Ctx} {r : Ren}
    (hr : RenRespects Γ Δ r) (B : Ty) (a : Interpret M B) (η : Env M Δ) :
    @Eq (Env M (B :: Γ)) (pullEnv (hr.lift B) (Env.cons a η))
      (Env.cons a (pullEnv hr η)) := by
  funext i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    rfl
  | succ i => rfl

theorem pullEnv_shift {M : Nat → Type u} {Γ : Ctx} (B : Ty)
    (a : Interpret M B) (η : Env M Γ) :
    @Eq (Env M Γ) (pullEnv (succ_respects Γ B) (Env.cons a η)) η := by
  rfl

theorem eval_renameData (M : Nat → Type u) {Γ Δ : Ctx} {r : Ren}
    (hr : RenRespects Γ Δ r) {A : Ty} (d : Deduction Γ A) (η : Env M Δ) :
    eval M (renameData hr d) η = eval M d (pullEnv hr η) := by
  induction d generalizing Δ r with
  | hyp i hi => rfl
  | @intro Γ A B b ih =>
    funext a
    change eval M (renameData (hr.lift A) b) (Env.cons a η) =
      eval M b (Env.cons a (pullEnv hr η))
    rw [ih (hr.lift A) (Env.cons a η)]
    exact congrArg (fun ξ : Env M (A :: Γ) => eval M b ξ) (pullEnv_lift hr A a η)
  | elim f a ihf iha =>
    change eval M (renameData hr f) η (eval M (renameData hr a) η) =
      eval M f (pullEnv hr η) (eval M a (pullEnv hr η))
    rw [ihf hr η, iha hr η]

theorem eval_weakenData (M : Nat → Type u) {Γ : Ctx} {A : Ty}
    (B : Ty) (d : Deduction Γ A) (a : Interpret M B) (η : Env M Γ) :
    eval M (weakenData B d) (Env.cons a η) = eval M d η := by
  unfold weakenData
  rw [eval_renameData]
  exact congrArg (fun ξ : Env M Γ => eval M d ξ) (pullEnv_shift B a η)

abbrev ProofSub (Γ Δ : Ctx) := ∀ {i : Nat} {A : Ty}, Lookup Γ i A → Deduction Δ A

def ProofSubReads {Γ Δ : Ctx} (θ : ProofSub Γ Δ) (σ : Sub) : Prop :=
  ∀ {i : Nat} {A : Ty} (hi : Lookup Γ i A), readback (θ hi) = σ i

def liftProofSub {Γ Δ : Ctx} (θ : ProofSub Γ Δ) (B : Ty) :
    ProofSub (B :: Γ) (B :: Δ) :=
  fun {i A} hi =>
    match i with
    | 0 => cast (congrArg (Deduction (B :: Δ)) (Option.some.inj hi)) (.hyp 0 rfl)
    | n + 1 => weakenData B (θ ((Lookup.succ_iff Γ B A n).mp hi))

theorem liftProofSub_reads {Γ Δ : Ctx} {θ : ProofSub Γ Δ} {σ : Sub}
    (hθ : ProofSubReads θ σ) (B : Ty) : ProofSubReads (liftProofSub θ B) (liftSub σ) := by
  intro i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    rfl
  | succ i =>
    change readback (weakenData B (θ hi)) = weaken (σ i)
    unfold weakenData weaken
    rw [renameData_readback, hθ hi]

def substData {Γ Δ : Ctx} (θ : ProofSub Γ Δ) {A : Ty} :
    Deduction Γ A → Deduction Δ A
  | .hyp _ hi => θ hi
  | @Deduction.intro _ B _ b => .intro (substData (liftProofSub θ B) b)
  | .elim f a => .elim (substData θ f) (substData θ a)

theorem substData_readback {Γ Δ : Ctx} {θ : ProofSub Γ Δ} {σ : Sub}
    (hθ : ProofSubReads θ σ) {A : Ty} (d : Deduction Γ A) :
    readback (substData θ d) = subst σ (readback d) := by
  induction d generalizing Δ σ with
  | hyp i hi => exact hθ hi
  | @intro Γ A B b ih =>
    exact congrArg (Raw.lam A) (ih (liftProofSub_reads hθ A))
  | elim f a ihf iha =>
    exact congrArg₂ Raw.app (ihf hθ) (iha hθ)

def substEnv (M : Nat → Type u) {Γ Δ : Ctx} (θ : ProofSub Γ Δ)
    (η : Env M Δ) : Env M Γ :=
  fun {_i _A} hi => eval M (θ hi) η

theorem substEnv_lift (M : Nat → Type u) {Γ Δ : Ctx} (θ : ProofSub Γ Δ)
    (B : Ty) (a : Interpret M B) (η : Env M Δ) :
    @Eq (Env M (B :: Γ)) (substEnv M (liftProofSub θ B) (Env.cons a η))
      (Env.cons a (substEnv M θ η)) := by
  funext i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    rfl
  | succ i =>
    exact eval_weakenData M B (θ hi) a η

theorem eval_substData (M : Nat → Type u) {Γ Δ : Ctx} (θ : ProofSub Γ Δ)
    {A : Ty} (d : Deduction Γ A) (η : Env M Δ) :
    eval M (substData θ d) η = eval M d (substEnv M θ η) := by
  induction d generalizing Δ with
  | hyp i hi => rfl
  | @intro Γ A B b ih =>
    funext a
    change eval M (substData (liftProofSub θ A) b) (Env.cons a η) =
      eval M b (Env.cons a (substEnv M θ η))
    rw [ih (liftProofSub θ A) (Env.cons a η)]
    exact congrArg (fun ξ : Env M (A :: Γ) => eval M b ξ) (substEnv_lift M θ A a η)
  | elim f a ihf iha =>
    change eval M (substData θ f) η (eval M (substData θ a) η) =
      eval M f (substEnv M θ η) (eval M a (substEnv M θ η))
    rw [ihf θ η, iha θ η]

def singleProofSub {Γ : Ctx} {B : Ty} (e : Deduction Γ B) : ProofSub (B :: Γ) Γ :=
  fun {i A} hi =>
    match i with
    | 0 => cast (congrArg (Deduction Γ) (Option.some.inj hi)) e
    | n + 1 => .hyp n ((Lookup.succ_iff Γ B A n).mp hi)

def substituteTop {Γ : Ctx} {A B : Ty} (b : Deduction (B :: Γ) A)
    (e : Deduction Γ B) : Deduction Γ A := substData (singleProofSub e) b

theorem singleProofSub_reads {Γ : Ctx} {B : Ty} (e : Deduction Γ B) :
    ProofSubReads (singleProofSub e) (singleSub (readback e)) := by
  intro i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    rfl
  | succ i => rfl

theorem substituteTop_readback {Γ : Ctx} {A B : Ty} (b : Deduction (B :: Γ) A)
    (e : Deduction Γ B) : readback (substituteTop b e) = subst0 (readback b) (readback e) := by
  exact substData_readback (singleProofSub_reads e) b

theorem substEnv_single (M : Nat → Type u) {Γ : Ctx} {B : Ty}
    (e : Deduction Γ B) (η : Env M Γ) :
    @Eq (Env M (B :: Γ)) (substEnv M (singleProofSub e) η)
      (Env.cons (eval M e η) η) := by
  funext i A hi
  cases i with
  | zero =>
    have hBA : B = A := Option.some.inj hi
    subst A
    rfl
  | succ i => rfl

theorem eval_substituteTop (M : Nat → Type u) {Γ : Ctx} {A B : Ty}
    (b : Deduction (B :: Γ) A) (e : Deduction Γ B) (η : Env M Γ) :
    eval M (substituteTop b e) η = eval M b (Env.cons (eval M e η) η) := by
  unfold substituteTop
  rw [eval_substData]
  exact congrArg (fun ξ : Env M (B :: Γ) => eval M b ξ) (substEnv_single M e η)

end Lemmatheca.TypeTheory.STLC.Semantics.Substitution
