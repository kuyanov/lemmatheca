import Lemmatheca.DenotationalModelsOfSimplyTypedLambdaTerms.Semantics

/-! Binary logical relations for the existing atom-and-arrow syntax and evaluator. -/

universe u v

namespace Lemmatheca.TypeTheory.STLC.Semantics.Logical

open Implicational

abbrev AtomicRel (M : Nat → Type u) (N : Nat → Type v) :=
  ∀ i, M i → N i → Prop

def Rel {M : Nat → Type u} {N : Nat → Type v} (R : AtomicRel M N) :
    (A : Ty) → Interpret M A → Interpret N A → Prop
  | .atom i, a, b => R i a b
  | .arrow A B, f, g => ∀ a b, Rel R A a b → Rel R B (f a) (g b)

def EnvRel {M : Nat → Type u} {N : Nat → Type v} (R : AtomicRel M N)
    {Γ : Ctx} (ρ : Env M Γ) (σ : Env N Γ) : Prop :=
  ∀ {i : Nat} {A : Ty} (h : Lookup Γ i A), Rel R A (ρ h) (σ h)

theorem arrow_of_no_related_inputs {M : Nat → Type u} {N : Nat → Type v}
    (R : AtomicRel M N) (A B : Ty)
    (h : ∀ a b, ¬ Rel R A a b)
    (f : Interpret M (.arrow A B)) (g : Interpret N (.arrow A B)) :
    Rel R (.arrow A B) f g := by
  intro a b hab
  exact False.elim (h a b hab)

theorem empty_envs_related {M : Nat → Type u} {N : Nat → Type v}
    (R : AtomicRel M N) (ρ : Env M []) (σ : Env N []) : EnvRel R ρ σ := by
  intro i A hi
  exact False.elim (Lookup.nil i A hi)

theorem cons_related {M : Nat → Type u} {N : Nat → Type v}
    {R : AtomicRel M N} {Γ : Ctx} {A : Ty}
    {a : Interpret M A} {b : Interpret N A}
    {ρ : Env M Γ} {σ : Env N Γ}
    (hab : Rel R A a b) (hρσ : EnvRel R ρ σ) :
    EnvRel R (Env.cons a ρ) (Env.cons b σ) := by
  intro i B hi
  cases i with
  | zero =>
    have hAB : A = B := Option.some.inj hi
    cases hAB
    exact hab
  | succ i =>
    exact hρσ ((Lookup.succ_iff Γ A B i).mp hi)

theorem fundamental {M : Nat → Type u} {N : Nat → Type v}
    (R : AtomicRel M N) {Γ : Ctx} {A : Ty} (d : Deduction Γ A)
    {ρ : Env M Γ} {σ : Env N Γ} (hρσ : EnvRel R ρ σ) :
    Rel R A (eval M d ρ) (eval N d σ) := by
  induction d with
  | hyp i hi => exact hρσ hi
  | intro d ih =>
    intro a b hab
    exact ih (cons_related hab hρσ)
  | elim d e ihd ihe =>
    exact ihd hρσ _ _ (ihe hρσ)

theorem related_of_readback_eq {M : Nat → Type u} {N : Nat → Type v}
    (R : AtomicRel M N) {Γ : Ctx} {A : Ty} (d e : Deduction Γ A)
    (h : readback d = readback e) {ρ : Env M Γ} {σ : Env N Γ}
    (hρσ : EnvRel R ρ σ) : Rel R A (eval M d ρ) (eval N e σ) := by
  have hd := fundamental R d hρσ
  have he := congrFun (eval_eq_of_readback_eq N d e h) σ
  rw [he] at hd
  exact hd

theorem represented_related {M : Nat → Type u} {N : Nat → Type v}
    (R : AtomicRel M N) {Γ : Ctx} {t : Raw} {A : Ty}
    {F : Env M Γ → Interpret M A} {G : Env N Γ → Interpret N A}
    (hF : Represented M Γ t A F) (hG : Represented N Γ t A G)
    {ρ : Env M Γ} {σ : Env N Γ} (hρσ : EnvRel R ρ σ) :
    Rel R A (F ρ) (G σ) := by
  rcases hF with ⟨d, hd, rfl⟩
  rcases hG with ⟨e, he, rfl⟩
  exact related_of_readback_eq R d e (hd.trans he.symm) hρσ

theorem equality_iff {M : Nat → Type u} (A : Ty) (x y : Interpret M A) :
    Rel (fun _ a b => a = b) A x y ↔ x = y := by
  revert x y
  induction A with
  | atom i => intro x y; exact Iff.rfl
  | arrow A B ihA ihB =>
    intro f g
    constructor
    · intro h
      funext a
      exact (ihB _ _).mp (h a a ((ihA _ _).mpr rfl))
    · intro h
      subst g
      intro a b hab
      have heq := (ihA a b).mp hab
      subst b
      exact (ihB _ _).mpr rfl

theorem equality_env_iff {M : Nat → Type u} {Γ : Ctx}
    (ρ σ : Env M Γ) : EnvRel (fun _ a b => a = b) ρ σ ↔ @Eq (Env M Γ) ρ σ := by
  constructor
  · intro h
    funext i A hi
    exact (equality_iff A _ _).mp (h hi)
  · intro h i A hi
    have heq := congrArg (fun τ : Env M Γ => τ hi) h
    exact (equality_iff A _ _).mpr heq

def graph {M : Nat → Type u} {N : Nat → Type v}
    (h : ∀ i, M i → N i) : AtomicRel M N :=
  fun i a b => h i a = b

theorem graph_arrow_iff {M : Nat → Type u} {N : Nat → Type v}
    (h : ∀ i, M i → N i) (i j : Nat)
    (f : M i → M j) (g : N i → N j) :
    Rel (graph h) (.arrow (.atom i) (.atom j)) f g ↔
      ∀ a, h j (f a) = g (h i a) := by
  constructor
  · intro hfg a
    exact hfg a (h i a) rfl
  · intro hfg a b hab
    change h i a = b at hab
    subst b
    exact hfg a

theorem iterator_commutes {M : Nat → Type u} {N : Nat → Type v}
    (d : Deduction [] (.arrow (.arrow (.atom 0) (.atom 0)) (.arrow (.atom 0) (.atom 0))))
    (h : ∀ i, M i → N i) (f : M 0 → M 0) (g : N 0 → N 0)
    (hfg : ∀ a, h 0 (f a) = g (h 0 a)) (a : M 0) :
    h 0 (eval M d (Env.empty M) f a) =
      eval N d (Env.empty N) g (h 0 a) := by
  have hd := fundamental (graph h) d
    (empty_envs_related (graph h) (Env.empty M) (Env.empty N))
  have hrel := (graph_arrow_iff h 0 0 f g).mpr hfg
  exact hd f g hrel a (h 0 a) rfl

def restrictedDiagonal {M : Nat → Type u}
    (S : ∀ i, M i → Prop) : AtomicRel M M :=
  fun i a b => a = b ∧ S i a

theorem restricted_arrow_iff {M : Nat → Type u}
    (S : ∀ i, M i → Prop) (f : M 0 → M 0) :
    Rel (restrictedDiagonal S) (.arrow (.atom 0) (.atom 0)) f f ↔
      ∀ a, S 0 a → S 0 (f a) := by
  constructor
  · intro h a ha
    exact (h a a ⟨rfl, ha⟩).2
  · intro h a b hab
    rcases hab with ⟨heq, ha⟩
    subst b
    exact ⟨rfl, h a ha⟩

theorem subset_evaluation {M : Nat → Type u}
    (S : ∀ i, M i → Prop)
    (d : Deduction [.arrow (.atom 0) (.atom 0), .atom 0] (.atom 0))
    (f : M 0 → M 0) (a : M 0)
    (hf : ∀ x, S 0 x → S 0 (f x)) (ha : S 0 a) :
    S 0 (eval M d
      (Env.cons (A := .arrow (.atom 0) (.atom 0)) f
        (Env.cons (A := .atom 0) a (Env.empty M)))) := by
  have hbase : EnvRel (restrictedDiagonal S) (Env.empty M) (Env.empty M) :=
    empty_envs_related (restrictedDiagonal S) (Env.empty M) (Env.empty M)
  have haRel : Rel (restrictedDiagonal S) (.atom 0) a a := ⟨rfl, ha⟩
  have hfRel := (restricted_arrow_iff S f).mpr hf
  exact (fundamental (restrictedDiagonal S) d
    (cons_related hfRel (cons_related haRel hbase))).2

end Lemmatheca.TypeTheory.STLC.Semantics.Logical
