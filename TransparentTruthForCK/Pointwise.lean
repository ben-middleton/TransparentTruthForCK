import TransparentTruthForCK.Soundness

namespace CK
namespace Model

/-- The discrete topology realizes ordinary pointwise quantification on any CK frame. -/
def pointwise (F : Frame W) (I : Interpretation D W) (nonempty : Nonempty D)
    (atomsUp : ∀ p ts, F.Up (I.pred p ts)) (eqUp : ∀ x y, F.Up (I.eqRel x y))
    (trUp : ∀ d, F.Up (I.tr d)) : Model D W where
  toInterpretation := I
  frame := F
  topology := Topology.discrete W
  inhabit := nonempty
  Adm := fun P => ∀ ρ, F.Up (P ρ)
  regular := fun h ρ => ⟨h ρ, trivial, trivial⟩
  atoms := fun p _ _ => atomsUp p _
  equality := fun _ _ _ => eqUp _ _
  truth := fun _ _ => trUp _
  top := fun _ _ _ _ _ _ => trivial
  bot := fun _ _ _ _ _ h => h
  meet := fun h k ρ _ _ e v => ⟨h ρ e v.1, k ρ e v.2⟩
  join := fun h k ρ _ _ e => Or.imp (h ρ e) (k ρ e)
  imp := fun _ _ _ => F.arrow_up _ _
  universal := by
    intro n P h ρ
    simp only [allRegion, Topology.discrete_interior]
    intro u v e all d
    exact h (extend d ρ) e (all d)
  existential := by
    intro n P h ρ
    simp only [exRegion, Topology.discrete_closure]
    rintro u v e ⟨d,hd⟩
    exact ⟨d,h (extend d ρ) e hd⟩
  reindex := fun h _ _ => h _

end Model
end CK
