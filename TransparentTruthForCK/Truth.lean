import TransparentTruthForCK.Arithmetic

namespace CK

/-- Truth of a sentence code has the sentence's extension at every world. -/
def Transparent (M : Model Nat W) := ∀ A : Sentence,
  M.tr (Coding.code A) = M.value A emptyEnv

/-- Each existential sentence true at the root has a numeral instance true
there. This supplies the witness in `omega_consistent`. -/
def RootWitnesses (M : Model Nat W) :=
  ∀ A : Formula 1, M.value (.ex A) emptyEnv M.frame.g →
    ∃ k, M.value (A.inst (Term.numeral k)) emptyEnv M.frame.g

namespace Model
variable (M : Model D W)

theorem root_iffF (A B : Formula n) (ρ : Env D n) :
    M.value (A.iffF B) ρ M.frame.g ↔ M.value A ρ = M.value B ρ := by
  change (M.frame.arrow _ _ M.frame.g ∧ M.frame.arrow _ _ M.frame.g) ↔ _
  rw [M.frame.root_arrow (M.up B ρ), M.frame.root_arrow (M.up A ρ)]
  exact ⟨fun ⟨ab,ba⟩ => region_ext (fun w => ⟨ab w,ba w⟩),
    fun eq => ⟨fun w => eq ▸ id, fun w => eq ▸ id⟩⟩

theorem root_all (A : Formula (n+1)) (ρ : Env D n) :
    M.value (.all A) ρ M.frame.g ↔ ∀ d, M.value A (extend d ρ) M.frame.g := by
  constructor
  · exact M.topology.interior_sub _ _
  · intro h
    exact ⟨full,M.topology.full_open,trivial,fun w _ d =>
      M.up A _ (M.frame.least w) (h d)⟩

theorem root_consistent (A : Formula n) (ρ : Env D n) (h : M.value A ρ M.frame.g) :
    ¬ M.value A.neg ρ M.frame.g := fun neg => neg _ _ (M.frame.root_edge _) h

end Model

/-- Bind all remaining free variables, newest first. -/
def Formula.universalClosure : {n : Nat} → Formula n → Sentence
  | 0, A => A
  | _+1, A => Formula.universalClosure (.all A)

theorem root_universalClosure (M : Model D W) (A : Formula n) :
    M.value A.universalClosure emptyEnv M.frame.g ↔ ∀ ρ, M.value A ρ M.frame.g := by
  induction n with
  | zero =>
    constructor
    · intro h ρ; have eq : ρ = emptyEnv := funext fun i => Fin.elim0 i; exact eq ▸ h
    · intro h; exact h _
  | succ n ih =>
    rw [Formula.universalClosure, ih]
    constructor
    · intro h ρ
      have eq : extend (ρ 0) (fun j => ρ j.succ) = ρ := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      exact eq ▸ (M.root_all A _).mp (h _) (ρ 0)
    · intro h ρ; exact (M.root_all A ρ).mpr fun _ => h _

namespace StandardArithmetic
variable {M : Model Nat W} (S : StandardArithmetic M)
include S

theorem transparent_iff_disquotation :
    Transparent M ↔ ∀ A, M.value (disquotation A) emptyEnv M.frame.g := by
  simp only [Transparent,disquotation,M.root_iffF]
  have h (A : Sentence) : M.value (.truth (quote A)) emptyEnv = M.tr (Coding.code A) := by
    change M.tr (Term.eval M.arith emptyEnv _) = _
    simp [quote, S.operations]
  simp only [h]

theorem uniform_instances (tr : Transparent M) (A : Formula n) (ρ : Env Nat n) :
    M.tr (Coding.code (A.close ρ)) = M.value A ρ :=
  (tr _).trans (S.value_close A ρ)

theorem root_all_numerals (A : Formula 1) :
    M.value (.all A) emptyEnv M.frame.g ↔
      ∀ k, M.value (A.inst (Term.numeral k)) emptyEnv M.frame.g := by
  simp only [M.root_all, S.value_numeral_instance]

theorem arithmetic_sound {Γ : Sentence → Prop}
    (valid : ∀ B, Γ B → M.value B emptyEnv M.frame.g) {A : Sentence}
    (arith : A.IsArithmetic) (d : Entails Γ A) : A.natHolds emptyEnv := by
  have h := M.entails_sound d emptyEnv valid
  rwa [S.value_arithmetic arith] at h

theorem true_arithmetic_iff {Γ : Sentence → Prop}
    (valid : ∀ B, Γ B → M.value B emptyEnv M.frame.g)
    (includesTA : ∀ B : Sentence, B.IsArithmetic → B.natHolds emptyEnv → Γ B)
    {A : Sentence} (arith : A.IsArithmetic) :
    Entails Γ A ↔ A.natHolds emptyEnv :=
  ⟨S.arithmetic_sound valid arith, fun h => Entails.hyp (includesTA _ arith h)⟩

end StandardArithmetic

theorem omega_consistent {M : Model Nat W} (h : RootWitnesses M) {Γ : Sentence → Prop}
    (valid : ∀ B, Γ B → M.value B emptyEnv M.frame.g) (A : Formula 1) :
    Entails Γ (.ex A) → ¬ ∀ k, Entails Γ (A.inst (Term.numeral k)).neg := by
  intro e allNeg
  obtain ⟨k,hk⟩ := h A (M.entails_sound e emptyEnv valid)
  exact M.root_consistent _ _ hk (M.entails_sound (allNeg k) emptyEnv valid)

theorem omega_consistent_universal {M : Model Nat W} (S : StandardArithmetic M)
    {Γ : Sentence → Prop} (valid : ∀ B, Γ B → M.value B emptyEnv M.frame.g) (A : Formula 1) :
    (∀ k, Entails Γ (A.inst (Term.numeral k))) → ¬ Entails Γ (Formula.all A).neg := by
  intro all d
  have h := (S.root_all_numerals A).mpr fun k => M.entails_sound (all k) emptyEnv valid
  exact M.root_consistent _ _ h (M.entails_sound d emptyEnv valid)

end CK
