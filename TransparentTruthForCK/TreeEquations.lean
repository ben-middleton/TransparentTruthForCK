import TransparentTruthForCK.TreeAlgebra

namespace CK.Coefficients.Tree
variable {K I J : Type}

/-- Labels at paths shorter than n determine the first n levels. -/
def Agree (n : Nat) (a b : Tree K) := ∀ p : Path K, p.length < n → a p = b p

namespace Agree
variable {n : Nat} {a b c d : Tree K}

theorem refl (a : Tree K) : Agree n a a := fun _ _ => rfl
theorem dual (h : Agree n a b) : Agree n (Tree.dual a) (Tree.dual b) :=
  fun p hp => by simp only [Tree.dual,h p hp]

theorem tensor_step (h : Agree n a b) (k : Agree n c d) :
    Agree (n+1) (tensor a c) (tensor b d) := by
  rintro (_|⟨(_|_),p⟩) hp
  · rfl
  · rename_i i; cases i
    · exact h p (Nat.lt_of_succ_lt_succ hp)
    · exact k p (Nat.lt_of_succ_lt_succ hp)
  · rfl

theorem tensor (h : Agree n a b) (k : Agree n c d) :
    Agree n (Tree.tensor a c) (Tree.tensor b d) := fun p hp => h.tensor_step k p (Nat.lt_succ_of_lt hp)

theorem sup (E : Indices J K) {f g : J → Tree K} (h : ∀ j, Agree n (f j) (g j)) :
    Agree n (Tree.sup E f) (Tree.sup E g) := by
  classical
  rintro (_|⟨(_|k),p⟩) hp
  · rfl
  · rfl
  · simp only [Tree.sup,sum,extend]
    split
    · exact h _ p (Nat.lt_trans (Nat.lt_succ_self _) hp)
    · rfl

theorem inf (E : Indices J K) {f g : J → Tree K} (h : ∀ j, Agree n (f j) (g j)) :
    Agree n (Tree.inf E f) (Tree.inf E g) := (sup E (fun j => (h j).dual)).dual

theorem two (h : Agree n a b) (k : Agree n c d) (i : Nat) :
    Agree n (Tree.two a c i) (Tree.two b d i) := by cases i <;> assumption
end Agree

variable (N : Indices Nat K)

/-- Choose an operation on representative trees which preserves every
finite level of agreement and induces the given operation on classes. -/
private def Lifts (f : (I → (presentation N).Carrier) → (presentation N).Carrier) :=
  ∃ F : (I → Tree K) → Tree K,
    (∀ {n s t}, (∀ i, Agree n (s i) (t i)) → Agree n (F s) (F t)) ∧
    ∀ s, (presentation N).embed (F s) = f (fun i => (presentation N).embed (s i))

private theorem lift_expression {f} (h : IndexedAlgebra.Expression (indexed N) I f) : Lifts N f := by
  let P := presentation N
  induction h with
  | lit x => exact ⟨fun _ => P.rep x,fun _ => .refl _,fun _ => P.mk_rep _⟩
  | read i => exact ⟨fun s => s i,fun h => h i,fun _ => rfl⟩
  | bin op _ _ l r =>
    obtain ⟨F,hF,vF⟩ := l
    obtain ⟨G,hG,vG⟩ := r
    cases op with
    | tensor => exact ⟨fun s => P.tensor (F s) (G s), fun h => (hF h).tensor (hG h),
        fun s => by rw [← P.binary_tensor, vF, vG]; rfl⟩
    | arrow => exact ⟨fun s => P.arrow (F s) (G s), fun h => ((hF h).tensor (hG h).dual).dual,
        fun s => by rw [← P.binary_arrow, vF, vG]; rfl⟩
    | meet => exact ⟨fun s => P.meet (F s) (G s), fun h => .inf N ((hF h).two (hG h)),
        fun s => by rw [← P.binary_meet, vF, vG]; rfl⟩
    | join => exact ⟨fun s => P.join (F s) (G s), fun h => .sup N ((hF h).two (hG h)),
        fun s => by rw [← P.binary_join, vF, vG]; rfl⟩
  | inf e fs _ ih =>
    refine ⟨fun s => inf e (fun j => (ih j).choose s),
      fun h => .inf e (fun j => (ih j).choose_spec.1 h), fun s => ?_⟩
    have mono {f g} (h : ∀ i, le (f i) (g i)) : le (inf e f) (inf e g) :=
      (inf_glb ..).mpr fun i => trans ((inf_glb ..).mp (refl _) i) (h i)
    rw [← P.many_mk _ mono]
    exact congrArg ((indexed N).inf e) (funext fun j => (ih j).choose_spec.2 s)
  | sup e fs _ ih =>
    refine ⟨fun s => sup e (fun j => (ih j).choose s),
      fun h => .sup e (fun j => (ih j).choose_spec.1 h), fun s => ?_⟩
    have mono {f g} (h : ∀ i, le (f i) (g i)) : le (sup e f) (sup e g) :=
      (sup_lub ..).mpr fun i => trans (h i) ((sup_lub ..).mp (refl _) i)
    rw [← P.many_mk _ mono]
    exact congrArg ((indexed N).sup e) (funext fun j => (ih j).choose_spec.2 s)

/-- Prefixing by the unit guards every equation, even a bare variable.
Each iteration then fixes one more level of every tree. -/
theorem solve (f : I → (I → (presentation N).Carrier) → (presentation N).Carrier)
    (formed : ∀ i, IndexedAlgebra.Expression (indexed N) I (f i)) :
    ∃ s, ∀ i, s i = f i s := by
  let P := presentation N
  let h i := lift_expression N (formed i)
  let F (s : I → Tree K) (i : I) := tensor unit ((h i).choose s)
  have step {n s t} (eq : ∀ i, Agree n (s i) (t i)) (i) : Agree (n+1) (F s i) (F t i) :=
    (Agree.refl unit).tensor_step ((h i).choose_spec.1 eq)
  let seq : Nat → I → Tree K := Nat.rec (fun _ => unit) (fun _ => F)
  have stable (m n : Nat) (le : n ≤ m) (i) : Agree n (seq m i) (seq n i) := by
    induction n generalizing m i with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih => cases m with
      | zero => contradiction
      | succ m => exact step (ih m (Nat.le_of_succ_le_succ le)) i
  let s (i : I) (p : Path K) := seq (p.length+1) i p
  have limit n i : Agree n (s i) (seq n i) :=
    fun p hp => (stable n _ hp i p (Nat.lt_succ_self _)).symm
  have fixed (i) : s i = F s i := funext fun p =>
    (step (limit p.length) i p (Nat.lt_succ_self _)).symm
  refine ⟨fun i => P.embed (s i),fun i => ?_⟩
  exact (congrArg P.embed (fixed i)).trans
    ((P.mk_eq.mpr (tensor_unit _)).trans ((h i).choose_spec.2 s))

end CK.Coefficients.Tree
