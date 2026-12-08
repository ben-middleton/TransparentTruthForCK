import TransparentTruthForCK.Completeness
import TransparentTruthForCK.Pointwise

namespace CK

inductive PropFormula where
  | var : Nat → PropFormula
  | top | bot
  | conj : PropFormula → PropFormula → PropFormula
  | disj : PropFormula → PropFormula → PropFormula
  | impl : PropFormula → PropFormula → PropFormula

namespace PropFormula
def sentence : PropFormula → Sentence
  | .var p => .atom p []
  | .top => .top
  | .bot => .bot
  | .conj a b => .conj a.sentence b.sentence
  | .disj a b => .disj a.sentence b.sentence
  | .impl a b => .impl a.sentence b.sentence

def value (F : Frame W) (val : Nat → Region W) : PropFormula → Region W
  | .var p => val p
  | .top => full
  | .bot => empty
  | .conj a b => inter (value F val a) (value F val b)
  | .disj a b => union (value F val a) (value F val b)
  | .impl a b => F.arrow (value F val a) (value F val b)

theorem value_eq (M : Model D W) (ρ : Env D 0) (a : PropFormula) :
    M.value a.sentence ρ = a.value M.frame (fun p => M.pred p []) := by
  induction a <;> simp_all [sentence,value,Model.value,eval]

def premises (Γ : PropFormula → Prop) : Sentence → Prop := fun x => ∃ a, Γ a ∧ x = a.sentence

/-- Propositional external consequence over all reduced frames and upset valuations. -/
theorem completeness (Γ : PropFormula → Prop) (b : PropFormula) :
    Entails (premises Γ) b.sentence ↔ ∀ (W : Type) (F : Frame W) (v : Nat → Region W),
      (∀ p, F.Up (v p)) → (∀ a, Γ a → a.value F v F.g) → b.value F v F.g := by
  constructor
  · intro d W F v up valid
    let I : Interpretation Nat W := ⟨standardArithmetic,fun p _ => v p,fun _ _ => empty,fun _ => empty⟩
    let M := Model.pointwise F I ⟨0⟩ (fun p _ => up p) (fun _ _ _ _ _ => id) (fun _ _ _ _ => id)
    have bridge (a : PropFormula) : M.value a.sentence emptyEnv = a.value F v := value_eq M _ a
    rw [← bridge]
    apply M.entails_sound d
    rintro _ ⟨a,ha,rfl⟩
    rw [bridge]
    exact valid a ha
  · intro valid
    apply neighborhood_completeness.mpr
    intro D W M ρ h
    rw [value_eq]
    apply valid
    · exact fun p => M.up (.atom p []) ρ
    · intro a ha
      rw [← value_eq M ρ]
      exact h _ ⟨a,ha,rfl⟩
end PropFormula
end CK
