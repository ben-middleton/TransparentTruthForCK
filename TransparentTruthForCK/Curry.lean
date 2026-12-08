import TransparentTruthForCK.Deduction

namespace CK
namespace Entails

/-- The forward half of the Curry biconditional consumes two occurrences of C. -/
theorem curry_two {Γ : Formula n → Prop} {C B : Formula n} (h : Entails Γ (C.iffF (C.impl B))) :
    Entails Γ ((C.power 2).impl B) := by
  obtain ⟨Δ,p,d⟩ := h
  have e := Deriv.mp (Deriv.mp (.andL d) (Deriv.ident (A := C))) (Deriv.ident (A := C))
  have perm : ((Δ ++ [C]) ++ [C]).Perm ([C,C] ++ Δ) := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using (List.perm_append_comm (l₁ := Δ) (l₂ := [C,C]))
  exact ⟨Δ,p,.impI (Deriv.productE (xs := List.replicate 2 C) (e.exchange perm))⟩

theorem curry_one {Γ : Formula n → Prop} {C B : Formula n} (h : Entails Γ (C.iffF (C.impl B)))
    (one : Entails Γ (C.impl B)) : Entails Γ B := by
  obtain ⟨Δ,p,d⟩ := h
  exact one.mp ((show Entails Γ ((C.impl B).impl C) from ⟨Δ,p,.andR d⟩).mp one)

end Entails
end CK
