import TransparentTruthForCK.Propositional
import TransparentTruthForCK.AlgebraSoundness

namespace CK.PropFormula

def algebraValue (B : ResiduatedLattice L) (v : Nat → L) : PropFormula → L
  | .var i => v i
  | .bot => B.zero
  | .top => B.one
  | .conj a b => B.meet (algebraValue B v a) (algebraValue B v b)
  | .disj a b => B.join (algebraValue B v a) (algebraValue B v b)
  | .impl a b => B.arrow (algebraValue B v a) (algebraValue B v b)

theorem algebra_completeness (Γ : PropFormula → Prop) (b : PropFormula) :
    Entails (premises Γ) b.sentence ↔ ∀ (L : Type) (B : ResiduatedLattice L)
      (_ : ∀ x, B.neg (B.neg x) = x)
      (_ : ∀ a x y, B.meet a (B.join x y) = B.join (B.meet a x) (B.meet a y))
      (v : Nat → L), (∀ a, Γ a → a.algebraValue B v = B.one) → b.algebraValue B v = B.one := by
  constructor
  · intro proof L B invol dist v yes
    let M : AlgebraModel Unit L := {
      algebra := B, invol := invol, distrib := dist, inf := fun f => f (), sup := fun f => f (),
      glb := fun _ _ => ⟨fun h i => by cases i; exact h,fun h => h ()⟩,
      lub := fun _ _ => ⟨fun h i => by cases i; exact h,fun h => h ()⟩,
      exDistrib := fun _ _ => rfl, arith := ⟨(),id,fun _ _ => (),fun _ _ => ()⟩,
      pred := fun p _ => v p, equal := fun _ _ => B.zero, truth := fun _ => B.zero }
    have eq (a : PropFormula) : M.value a.sentence Fin.elim0 = a.algebraValue B v := by
      induction a <;> simp_all [AlgebraModel.value,sentence,algebraValue,M]
    rw [← eq]
    apply M.entails_sound proof
    rintro _ ⟨a,ha,rfl⟩
    rw [eq]; exact yes _ ha
  · intro valid
    apply Classical.byContradiction
    intro missed
    let ρ := Henkin.names (n := 0)
    let A (a : PropFormula) := Henkin.ground a.sentence ρ
    have bad : ¬ Henkin.Conseq (Henkin.namedTheory (premises Γ)) (A b) := fun h => missed (Henkin.conservative h)
    obtain ⟨V,inc,no⟩ := Henkin.witness_extension _ _ 0 (fun x ⟨s,_,eq⟩ => by
      subst x; intro p q v _
      change s.subst _ = s.subst _
      exact congrArg (fun σ => s.subst σ) (funext fun i => i.elim0)) bad
    let val (i : Nat) := V.val (A (.var i))
    have eq (a : PropFormula) : a.algebraValue V.algebra val = V.val (A a) := by
      induction a <;> simp_all only [algebraValue,V.val_arrow,V.val_join,V.val_meet] <;> rfl
    have h := valid _ V.algebra (V.frameLaws no).invol (V.frameLaws no).distrib val (fun a ha => by
      rw [eq,V.val_top]; exact inc _ ⟨_,⟨a,ha,rfl⟩,rfl⟩)
    rw [eq,V.val_top] at h
    exact no h

end CK.PropFormula
