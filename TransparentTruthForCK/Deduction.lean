import TransparentTruthForCK.Calculus

namespace CK
namespace Formula
def product : List (Formula n) → Formula n
  | [] => .top
  | a :: as => a.fusion (product as)

def power (A : Formula n) (k : Nat) : Formula n := product (List.replicate k A)
end Formula

namespace Deriv
theorem productI (xs : List (Formula n)) : Deriv xs (Formula.product xs) := by
  induction xs with
  | nil => exact topI
  | cons a xs ih => exact fusionI (Δ := [a]) ident ih

theorem productE {xs Δ : List (Formula n)} {B : Formula n} (d : Deriv (xs ++ Δ) B) :
    Deriv (Formula.product xs :: Δ) B := by
  induction xs generalizing Δ with
  | nil => exact weak d
  | cons a xs ih =>
    apply fusionE
    apply exchange (List.Perm.swap _ _ _)
    apply ih
    exact d.exchange (List.perm_middle.symm)
end Deriv

private theorem split_support (xs : List (Formula n)) (Γ : Formula n → Prop)
    (A : Formula n) (s : ∀ X ∈ xs, Γ X ∨ X = A) :
    ∃ k ys, (∀ X ∈ ys, Γ X) ∧ xs.Perm (List.replicate k A ++ ys) := by
  classical
  induction xs with
  | nil => exact ⟨0,[],by simp, .nil⟩
  | cons x xs ih =>
    obtain ⟨k,ys,sub,p⟩ := ih (fun X m => s X (List.mem_cons_of_mem _ m))
    by_cases eq : x = A
    · subst x
      exact ⟨k+1,ys,sub,by simpa [List.replicate_succ] using p.cons A⟩
    · have hx := (s x (by simp)).resolve_right eq
      exact ⟨k,x :: ys,by simpa using And.intro hx sub, (p.cons x).trans List.perm_middle.symm⟩

/-- Discharging a reusable premise records how many occurrences the derivation used. -/
theorem Entails.local_deduction {Γ : Formula n → Prop} {A B : Formula n} :
    Entails (fun X => Γ X ∨ X = A) B ↔ ∃ k, Entails Γ ((A.power k).impl B) := by
  constructor
  · rintro ⟨xs,sub,d⟩
    obtain ⟨k,ys,s,p⟩ := split_support xs Γ A sub
    exact ⟨k,ys,s,.impI (Deriv.productE (d.exchange p))⟩
  · rintro ⟨k,h⟩
    apply Entails.mp (h.mono (fun _ v => Or.inl v))
    refine ⟨List.replicate k A, ?_, Deriv.productI _⟩
    intro X m
    exact Or.inr (List.eq_of_mem_replicate m)

end CK
