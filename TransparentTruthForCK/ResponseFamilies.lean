import TransparentTruthForCK.Algebra

namespace CK

/-- A response acts uniformly on an input. Only constant responses and tagged
inputs are needed to establish the key numeral-witness property of family joins. -/
structure TaggedInputs (D : Type) where
  initial : D
  apply : D → D → D
  const : ∀ v, ∃ e, ∀ u, apply e u = v
  read : D → Option (Nat × D)
  tag : Nat → D → D
  read_tag : ∀ i u, read (tag i u) = some (i,u)

namespace TaggedInputs
variable (T : TaggedInputs D) (B : PositiveAlgebra L)

def reduces (P Q : D → L) := ∃ e, ∀ u, B.le (P u) (Q (T.apply e u))

def taggedJoin (P : Nat → D → L) (u : D) : L :=
  match T.read u with
  | none => B.zero
  | some (i,v) => P i v

theorem unit_reduces_iff (P : D → L) :
    T.reduces B (fun _ => B.one) P ↔ ∃ u, P u = B.one := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,B.antisymm (B.greatest _) (h T.initial)⟩
  · rintro ⟨v,h⟩
    obtain ⟨e,constant⟩ := T.const v
    exact ⟨e,fun u => by rw [constant,h]; exact B.refl _⟩

theorem unit_taggedJoin (nontrivial : B.one ≠ B.zero) (P : Nat → D → L) :
    T.reduces B (fun _ => B.one) (T.taggedJoin B P) ↔
      ∃ i, T.reduces B (fun _ => B.one) (P i) := by
  simp only [T.unit_reduces_iff B]
  constructor
  · rintro ⟨u,h⟩
    unfold taggedJoin at h
    cases tag : T.read u with
    | none => rw [tag] at h; exact (nontrivial h.symm).elim
    | some pair => exact ⟨pair.1,pair.2,by simpa only [tag] using h⟩
  · rintro ⟨i,u,h⟩
    exact ⟨T.tag i u,by simp [taggedJoin,T.read_tag,h]⟩

end TaggedInputs
end CK
