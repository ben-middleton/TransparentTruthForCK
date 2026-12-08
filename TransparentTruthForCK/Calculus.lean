import TransparentTruthForCK.Syntax

namespace CK
open Formula

/-- A list records occurrences. Exchange makes their order immaterial. -/
inductive Deriv : {n : Nat} → List (Formula n) → Formula n → Prop where
  | ident {n : Nat} {A : Formula n} : Deriv [A] A
  | exchange {n : Nat} {A : Formula n} {Δ Θ : List (Formula n)} : List.Perm Δ Θ → Deriv Δ A → Deriv Θ A
  | weak {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ B → Deriv (A :: Δ) B
  | cut {n : Nat} {A B : Formula n} {Δ Θ : List (Formula n)} : Deriv Δ A → Deriv (A :: Θ) B → Deriv (Δ ++ Θ) B
  | impI {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv (A :: Δ) B → Deriv Δ (impl A B)
  | mp {n : Nat} {A B : Formula n} {Δ Θ : List (Formula n)} : Deriv Δ (impl A B) → Deriv Θ A → Deriv (Δ ++ Θ) B
  | dne {n : Nat} {A : Formula n} {Δ : List (Formula n)} : Deriv Δ A.neg.neg → Deriv Δ A
  | andI {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ A → Deriv Δ B → Deriv Δ (conj A B)
  | andL {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ (conj A B) → Deriv Δ A
  | andR {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ (conj A B) → Deriv Δ B
  | orL {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ A → Deriv Δ (disj A B)
  | orR {n : Nat} {A B : Formula n} {Δ : List (Formula n)} : Deriv Δ B → Deriv Δ (disj A B)
  | orE {n : Nat} {A B C : Formula n} {Δ : List (Formula n)} : Deriv (A :: Δ) C → Deriv (B :: Δ) C → Deriv (disj A B :: Δ) C
  | topI {n} : Deriv (n := n) [] .top
  | botE {n : Nat} {C : Formula n} {Δ : List (Formula n)} : Deriv Δ .bot → Deriv Δ C
  | distrib {n : Nat} {H A B : Formula n} {Δ : List (Formula n)} : Deriv Δ (conj H (disj A B)) → Deriv Δ (disj (conj H A) (conj H B))
  | allI {n : Nat} {Δ : List (Formula n)} {A : Formula (n+1)} : Deriv (Δ.map weaken) A → Deriv Δ (.all A)
  | allE {n : Nat} {Δ : List (Formula n)} {A : Formula (n+1)} : Deriv Δ (.all A) → (t : Term _) → Deriv Δ (A.inst t)
  | exI {n : Nat} {Δ : List (Formula n)} {A : Formula (n+1)} : (t : Term _) → Deriv Δ (A.inst t) → Deriv Δ (.ex A)
  | exE {n : Nat} {C : Formula n} {Δ : List (Formula n)} {A : Formula (n+1)} : Deriv (A :: Δ.map weaken) C.weaken → Deriv (.ex A :: Δ) C
  | exDistrib {n : Nat} {H : Formula n} {Δ : List (Formula n)} {A : Formula (n+1)} : Deriv Δ (conj H (.ex A)) → Deriv Δ (.ex (conj H.weaken A))

variable {n : Nat} {A B C : Formula n} {Δ Θ : List (Formula n)}
variable {Γ Γ' Ξ : Formula n → Prop}

/-- CK consequence from reusable premises. A finite support may contain repetitions. -/
def Entails (Γ : Formula n → Prop) (A : Formula n) : Prop :=
  ∃ Δ, (∀ B ∈ Δ, Γ B) ∧ Deriv Δ A

namespace Deriv

theorem cutViaImp (l : Deriv Δ A) (r : Deriv (A :: Θ) B) : Deriv (Δ ++ Θ) B :=
  (Deriv.mp (.impI r) l).exchange List.perm_append_comm

theorem fusionI (a : Deriv Δ A) (b : Deriv Θ B) : Deriv (Δ ++ Θ) (fusion A B) := by
  apply impI
  exact mp (mp (Δ := [impl A B.neg]) ident a) b |>.exchange (by simp)

theorem fusionE (d : Deriv (A :: B :: Δ) C) : Deriv (fusion A B :: Δ) C := by
  apply dne
  apply impI
  have e : Deriv (C.neg :: A :: B :: Δ) (.bot) := mp (Δ := [C.neg]) ident d
  have h : Deriv (B :: A :: C.neg :: Δ) (.bot) :=
    e.exchange ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _ |>.trans
      (List.Perm.swap _ _ _)))
  have k := impI (impI h)
  exact (mp (Δ := [fusion A B]) ident k).exchange (List.Perm.swap _ _ _)

end Deriv

namespace Entails
theorem hyp (h : Γ A) : Entails Γ A :=
  ⟨[A], by simpa using h, .ident⟩

theorem external_duplication (A : Formula n) : Entails (· = A) (A.fusion A) :=
  ⟨[A,A], by simp, Deriv.fusionI (Δ := [A]) .ident (Θ := [A]) .ident⟩

theorem mono (h : Entails Γ A) (incl : ∀ B, Γ B → Γ' B) : Entails Γ' A := by
  obtain ⟨Δ, sub, d⟩ := h
  exact ⟨Δ, fun B mem => incl B (sub B mem), d⟩
theorem mp (f : Entails Γ (impl A B)) (a : Entails Γ A) : Entails Γ B := by
  obtain ⟨Δ, h, d⟩ := f
  obtain ⟨Θ, k, e⟩ := a
  exact ⟨Δ ++ Θ, fun C m => (List.mem_append.mp m).elim (h C) (k C), .mp d e⟩
theorem trans (h : Entails Ξ B) (prem : ∀ A, Ξ A → Entails Γ A) : Entails Γ B := by
  obtain ⟨Δ, sub, d⟩ := h
  induction Δ generalizing B with
  | nil => exact ⟨[], by simp, d⟩
  | cons A Δ ih =>
    exact mp (ih (fun X m => sub X (List.mem_cons_of_mem _ m)) (.impI d))
      (prem A (sub A (by simp)))

theorem compact : Entails Γ A ↔ ∃ Δ : List _, (∀ B ∈ Δ, Γ B) ∧ Entails (· ∈ Δ) A := by
  constructor
  · rintro ⟨Δ, h, d⟩
    exact ⟨Δ, h, Δ, fun _ m => m, d⟩
  · rintro ⟨Δ, h, d⟩
    exact d.mono h

end Entails
end CK
