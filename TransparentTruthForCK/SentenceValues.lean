import TransparentTruthForCK.Truth

namespace CK

/-- Propositional operations, independent of the existence of infinite bounds. -/
structure FinitaryOps (K : Type) where
  zero : K
  one : K
  meet : K → K → K
  join : K → K → K
  arrow : K → K → K

/-- Operations used by the simultaneous sentence equations. -/
structure ValueOps (K : Type) extends FinitaryOps K where
  infimum : (Nat → K) → K
  supremum : (Nat → K) → K

/-- An address is a formula with a numerical assignment to all its free variables. -/
abbrev Address := (n : Nat) × Formula n × Env Nat n

def address (A : Formula n) (ρ : Env Nat n) : Address := ⟨n,A,ρ⟩

noncomputable def lookup (zero : K) (table : Address → K) (k : Nat) : K := by
  classical
  exact if h : ∃ A : Sentence, Coding.code A = k then table (address h.choose emptyEnv) else zero

theorem lookup_code (z : K) (table : Address → K) (A : Sentence) :
    lookup z table (Coding.code A) = table (address A emptyEnv) := by
  classical
  have h : ∃ B : Sentence, Coding.code B = Coding.code A := ⟨A,rfl⟩
  simp only [lookup, dif_pos h, (Coding.code_eq _ _).mp h.choose_spec]

theorem lookup_noncode (z : K) (table : Address → K) (k : Nat)
    (h : ¬ ∃ A : Sentence, Coding.code A = k) : lookup z table k = z := by
  classical
  simp [lookup,h]

namespace ValueOps
/-- A quantifier reads all the instances in the table. A truth atom reads the
address of its sentence even when there is a cycle of references. -/
noncomputable def body (O : ValueOps K) (base : Nat → List Nat → K) (table : Address → K)
    (i : Address) : K :=
  let ⟨_,A,ρ⟩ := i
  match A with
  | .atom p ts => base p (ts.map (Term.eval standardArithmetic ρ))
  | .equal t u => if t.eval standardArithmetic ρ = u.eval standardArithmetic ρ then O.one else O.zero
  | .truth t => lookup O.zero table (t.eval standardArithmetic ρ)
  | .top => O.one
  | .bot => O.zero
  | .conj a b => O.meet (table (address a ρ)) (table (address b ρ))
  | .disj a b => O.join (table (address a ρ)) (table (address b ρ))
  | .impl a b => O.arrow (table (address a ρ)) (table (address b ρ))
  | .all a => O.infimum (fun d => table (address a (extend d ρ)))
  | .ex a => O.supremum (fun d => table (address a (extend d ρ)))

def Solves (O : ValueOps K) (base : Nat → List Nat → K) (table : Address → K) :=
  ∀ i, table i = O.body base table i
end ValueOps

/-- The extension map properties used in the passage from values to worlds. -/
structure Representation (O : ValueOps K) (W : Type) where
  frame : Frame W
  topology : Topology W
  ext : K → Region W
  up : ∀ k, frame.Up (ext k)
  isOpen : ∀ k, topology.IsOpen (ext k)
  closed : ∀ k, topology.Closed (ext k)
  zero : ext O.zero = empty
  one : ext O.one = full
  meet : ∀ a b, ext (O.meet a b) = inter (ext a) (ext b)
  join : ∀ a b, ext (O.join a b) = union (ext a) (ext b)
  arrow : ∀ a b, ext (O.arrow a b) = frame.arrow (ext a) (ext b)
  infimum : ∀ f, ext (O.infimum f) = allRegion topology (fun d => ext (f d))
  supremum : ∀ f, ext (O.supremum f) = exRegion topology (fun d => ext (f d))
  root : ∀ k, ext k frame.g ↔ k = O.one

namespace Representation
variable {O : ValueOps K} (R : Representation O W)
variable (base : Nat → List Nat → K) (table : Address → K)

noncomputable def interpretation : Interpretation Nat W where
  arith := standardArithmetic
  eqRel := fun a b => constantRegion (a = b)
  pred := fun p ts => R.ext (base p ts)
  tr := fun k => R.ext (lookup O.zero table k)

theorem truth_lemma (sol : O.Solves base table) (A : Formula n) (ρ : Env Nat n) :
    eval R.frame R.topology (R.interpretation base table) A ρ = R.ext (table (address A ρ)) := by
  induction A with
  | equal t u =>
    rw [sol (address (.equal t u) ρ)]
    change constantRegion (_ = _) = R.ext (if _ then _ else _)
    split <;> rename_i h
    · rw [R.one]; exact region_ext fun _ => iff_true_intro h
    · rw [R.zero]; exact region_ext fun _ => iff_false_intro h
  | atom p ts => rw [sol (address (.atom p ts) ρ)]; rfl
  | truth t => rw [sol (address (.truth t) ρ)]; rfl
  | top => rw [sol (address .top ρ)]; exact R.one.symm
  | bot => rw [sol (address .bot ρ)]; exact R.zero.symm
  | conj a b ha hb => rw [sol (address (.conj a b) ρ)]; simpa only [eval,ha,hb] using (R.meet _ _).symm
  | disj a b ha hb => rw [sol (address (.disj a b) ρ)]; simpa only [eval,ha,hb] using (R.join _ _).symm
  | impl a b ha hb => rw [sol (address (.impl a b) ρ)]; simpa only [eval,ha,hb] using (R.arrow _ _).symm
  | all a ha => rw [sol (address (.all a) ρ)]; simpa only [eval,ha] using (R.infimum _).symm
  | ex a ha => rw [sol (address (.ex a) ρ)]; simpa only [eval,ha] using (R.supremum _).symm

/-- Admissible families are precisely those presented by a formula. -/
noncomputable def model (sol : O.Solves base table) : Model Nat W :=
  Model.ofRegularFormulas R.frame R.topology (R.interpretation base table) ⟨0⟩ (by
    intro n A ρ
    rw [R.truth_lemma base table sol]
    exact ⟨R.up _,R.isOpen _,R.closed _⟩)

variable (sol : O.Solves base table)
theorem standard : StandardArithmetic (R.model base table sol) := ⟨rfl,fun _ _ _ => Iff.rfl⟩

theorem transparent : Transparent (R.model base table sol) := by
  intro A
  change R.ext (lookup O.zero table (Coding.code A)) = _
  rw [lookup_code]
  exact (R.truth_lemma base table sol A emptyEnv).symm

theorem noncode (k : Nat) (h : ¬ ∃ A : Sentence, Coding.code A = k) :
    (R.model base table sol).tr k = empty := by
  change R.ext (lookup O.zero table k) = _
  rw [lookup_noncode _ _ _ h, R.zero]

theorem witnesses (prime : ∀ f, O.supremum f = O.one → ∃ k, f k = O.one) :
    RootWitnesses (R.model base table sol) := by
  intro A h
  change eval R.frame R.topology (R.interpretation base table) _ _ R.frame.g at h
  rw [R.truth_lemma base table sol, R.root, sol] at h
  obtain ⟨k,hk⟩ := prime _ h
  refine ⟨k,?_⟩
  rw [(R.standard base table sol).value_numeral_instance]
  change eval R.frame R.topology (R.interpretation base table) _ _ R.frame.g
  rw [R.truth_lemma base table sol, R.root]
  exact hk

end Representation
end CK
