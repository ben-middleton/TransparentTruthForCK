import TransparentTruthForCK.ProofBudget

namespace CK.Coefficients

inductive Head where | unit | product | sum
abbrev Path (K : Type) := List (Bool ⊕ K)

/-- A tree assigns a polarity and a constructor to each finite path.
Boolean directions lead to factors and K directions to summands. A node
may have unused directions, so the constructors give them default labels. -/
abbrev Tree (K : Type) := Path K → Bool × Head

namespace Tree
variable {K : Type}

def dual (a : Tree K) : Tree K := fun p => (!(a p).1, (a p).2)
@[simp] theorem dual_dual (a : Tree K) : dual (dual a) = a := by funext p; simp [dual]

def unit : Tree K := fun _ => (true,.unit)
def tensor (a b : Tree K) : Tree K
  | [] => (true,.product)
  | .inl true :: p => b p
  | .inl false :: p => a p
  | .inr _ :: _ => (true,.product)

def sum (f : K → Tree K) : Tree K
  | .inr i :: p => f i p
  | _ => (true,.sum)

theorem tensor_inj {a b c d : Tree K} (h : tensor a b = tensor c d) : a = c ∧ b = d :=
  ⟨funext fun p => congrFun h (.inl false :: p), funext fun p => congrFun h (.inl true :: p)⟩

theorem sum_inj {f g : K → Tree K} (h : sum f = sum g) : f = g :=
  funext fun i => funext fun p => congrFun h (.inr i :: p)

open Bag
abbrev Context (K : Type) := Bag (Tree K)

mutual
  /-- One-sided affine proofs. An identity may have side formulas, and
  padding permits leaving part of the available proof forest unused. -/
  inductive Derives : Budget K → Context K → Prop where
    | ident (a : Tree K) : Derives p (single a + (single (dual a) + Γ))
    | intro : Rule a p Γ → Derives p (single a + Γ)
    | pad : Derives p Γ → Step p q → Derives q Γ

  /-- The last logical rule introduces one distinguished tree. Products
  split the context. The dual of a sum needs a proof in the same context
  for every summand. The step witnesses record the available subproofs. -/
  inductive Rule : Tree K → Budget K → Context K → Prop where
    | unit : Rule unit p Γ
    | tensor : Derives p (single a + Γ) → Derives q (single b + Δ) → Step (p + q) r →
        Rule (tensor a b) r (Γ + Δ)
    | par : Derives p (single (dual a) + (single (dual b) + Γ)) → Step p q →
        Rule (dual (tensor a b)) q Γ
    | sum (f : K → Tree K) (i : K) : Derives p (single (f i) + Γ) → Step p q →
        Rule (sum f) q Γ
    | all (f : K → Tree K) {ps : K → Budget K} : (∀ i, Derives (ps i) (single (dual (f i)) + Γ)) →
        (∀ i, Step (ps i) q) → Rule (dual (sum f)) q Γ
end

namespace Derives
variable {a b : Tree K} {p q : Budget K} {Γ Δ : Context K}

theorem rearrange {Γ' : Context K} (h : Derives p Γ) (eq : Γ = Γ') : Derives p Γ' := eq ▸ h

theorem exchange (h : Derives p (single a + (single b + Γ))) :
    Derives p (single b + (single a + Γ)) := h.rearrange (by ac_rfl)

theorem add (h : Derives p Γ) (r : Budget K) (Θ : Context K) :
    Derives (p + r) (Γ + Θ) := by
  induction h using Derives.rec
      (motive_2 := fun a p Γ _ => Rule a (p + r) (Γ + Θ)) with
  | intro _ ih => rw [assoc]; exact .intro ih
  | ident => rw [assoc,assoc]; exact .ident _
  | unit => exact .unit
  | tensor l _ s _ ih => rw [assoc]; rw [assoc] at ih; exact .tensor l ih (by rw [← assoc]; exact s.add _)
  | par _ s ih => exact .par (by rw [assoc,assoc] at ih; exact ih) (s.add _)
  | sum _ _ _ s ih => exact .sum _ _ (by rw [assoc] at ih; exact ih) (s.add _)
  | all _ _ s ih => exact .all _ (fun i => by rw [← assoc]; exact ih i) (fun i => (s i).add _)
  | pad _ s ih => exact .pad ih (s.add _)

/-- The spare forest r lets the induction hypothesis apply to just
part of the available forest. A cut uses no more than the two inputs. -/
private def CutAt (n : Budget K) :=
  ∀ {p q : Budget K} {a : Tree K} {Γ Δ : Context K}, Derives p (single a + Γ) →
    Derives q (single (dual a) + Δ) → ∀ r, p + q + r = n → Derives (p + q) (Γ + Δ)

/-- Move the cut past the last rule, or exhibit that rule with the cut
formula as its principal occurrence. The other proof is needed only in
the premise containing the cut occurrence. -/
private theorem commute (d : Derives p (single a + Γ)) (e : Derives q (single (dual a) + Δ))
    (smaller : ∀ {r}, Step r p → CutAt (r + q)) :
    Derives (p + q) (Γ + Δ) ∨ Rule a p Γ := by
  have ih {r x Θ} (s : Step (r + x) p) (l : Derives r (single a + Θ)) : Derives (r + q) (Θ + Δ) :=
    smaller s l e x (by ac_rfl)
  generalize eq : single a + Γ = C at d
  cases d with
  | ident b =>
    left
    rcases focus eq with ⟨rfl,rfl⟩ | ⟨x,h,rfl⟩
    · rw [swap p,assoc,swap _ Δ,← assoc]; exact e.add _ _
    rcases focus h.symm with ⟨rfl,rfl⟩ | ⟨y,hy,hx⟩
    · rw [dual_dual] at e
      rw [swap p,assoc,swap _ Δ,← assoc]; exact e.add _ _
    · rw [hx,assoc,assoc]; exact .ident b
  | intro last =>
    rcases focus eq with ⟨rfl,rfl⟩ | ⟨x,h,rfl⟩
    · exact .inr last
    left; rw [assoc]; apply Derives.intro
    cases last with
    | unit => exact .unit
    | tensor l r s =>
      rcases Bag.split h.symm with ⟨y,rfl,rfl⟩ | ⟨y,rfl,rfl⟩
      · rw [assoc y,swap _ Δ,← assoc y]
        exact .tensor ((ih s l.exchange).rearrange (assoc ..)) r (by rw [assoc,swap q,← assoc]; exact s.add _)
      · rw [assoc]
        exact .tensor l ((ih (by rw [swap]; exact s) r.exchange).rearrange (assoc ..)) (by rw [← assoc]; exact s.add _)
    | par l s =>
      subst_vars
      apply Rule.par _ (s.add _)
      rw [← assoc,← assoc]
      apply ih (x := 0) s
      exact l.rearrange (by ac_rfl)
    | sum f i l s =>
      subst_vars
      apply Rule.sum f i _ (s.add _)
      rw [← assoc]; apply ih (x := 0) s
      exact l.rearrange (by ac_rfl)
    | all f l s =>
      subst_vars
      apply Rule.all f _ (fun i => (s i).add _)
      intro i; rw [← assoc]; apply ih (x := 0) (s i)
      exact (l i).rearrange (by ac_rfl)
  | pad d s =>
    subst C; exact .inl (.pad (ih (x := 0) s d) (s.add _))

/-- When both last rules act on the cut, the root labels leave just
product against its dual, or a chosen summand against all summands. -/
private theorem principal_pos (u : Rule a p Γ) (v : Rule b q Δ)
    (eq : dual a = b) (pos : (a []).1 = true)
    (smaller : ∀ {r}, Step r p → CutAt (r + q)) :
    Derives (p + q) (Γ + Δ) := by
  cases u <;> try contradiction
  all_goals cases v <;> try (have t := congrFun eq []; simp [dual,Tree.unit,Tree.tensor,Tree.sum] at t; done)
  case tensor.par p₁ a γ p₂ b δ hp hq st r c d se e =>
    obtain ⟨rfl,rfl⟩ := tensor_inj (by simpa using congrArg dual eq)
    have cut : CutAt (p₁ + p₂ + q) := smaller st
    have first : Derives (p₁ + q) (single (dual b) + (γ + Δ)) :=
      (cut hp (e.pad se) p₂ (by ac_rfl)).rearrange (by ac_rfl)
    have second := cut hq first 0 (by simp only [add_zero]; ac_rfl)
    rw [show p₂ + (p₁ + q) = p₁ + p₂ + q by ac_rfl] at second
    exact (second.pad (st.add _)).rearrange (by ac_rfl)
  case sum.all p₁ f i s d g ps se e =>
    obtain rfl := sum_inj (by simpa using congrArg dual eq)
    exact (smaller s d ((e i).pad (se i)) 0 rfl).pad (s.add _)

/-- Induct on the two proof trees taken together, leaving any unused trees
in the forest. At a product cut both recursive cuts fit in the same smaller
forest, since the first cut uses only one factor and the dual proof. -/
private theorem cut_at {n : Budget K} (h : Acc Step n) : CutAt n := by
  induction h with
  | intro n _ ih =>
    intro p q a Γ Δ d e z eq
    subst n
    have smaller {r} (s : Step r (p + q)) : CutAt r := by
      intro i j t A B x y c hc
      exact ih _ (s.add z) x y (c + z) (by rw [← assoc,hc])
    have left {r} (s : Step r p) : CutAt (r + q) := smaller (s.add q)
    have right {r} (s : Step r q) : CutAt (r + p) := by rw [swap]; exact smaller (s.add_left p)
    rcases commute d e left with res | u
    · exact res
    have d' : Derives p (single (dual (dual a)) + Γ) := by rwa [dual_dual]
    rcases commute e d' right with res | v
    · rwa [swap p,swap Γ]
    cases pos : (a []).1 with
    | true => exact principal_pos u v rfl pos left
    | false =>
      rw [swap p,swap Γ]
      exact principal_pos v u (dual_dual a) (by simp [dual,pos]) right

end Derives

/-- Forget the proof shape once cut has been proved admissible. -/
def Provable (Γ : Context K) := ∃ r : Rank K, Derives (single r) Γ

namespace Provable
variable {a b : Tree K} {Γ Δ : Context K}

theorem cut (d : Provable (single a + Γ)) (e : Provable (single (dual a) + Δ)) :
    Provable (Γ + Δ) := by
  obtain ⟨p,hp⟩ := d
  obtain ⟨q,hq⟩ := e
  have h := Derives.cut_at (Step.acc_add (Step.acc p) (Step.acc q)) hp hq 0 rfl
  exact ⟨.fork p q,.pad h (.expose (.fork p q) 0)⟩

theorem rearrange {Γ' : Context K} (h : Provable Γ) (eq : Γ = Γ') : Provable Γ' := eq ▸ h
theorem ident (a : Tree K) : Provable (single a + single (dual a)) :=
  ⟨.leaf,.ident (Γ := 0) a⟩
theorem unit (Γ : Context K) : Provable (single Tree.unit + Γ) := ⟨.leaf,.intro .unit⟩

theorem tensor (l : Provable (single a + Γ)) (r : Provable (single b + Δ)) :
    Provable (single (Tree.tensor a b) + (Γ + Δ)) := by
  obtain ⟨p,h⟩ := l
  obtain ⟨q,k⟩ := r
  exact ⟨.fork p q,.intro (.tensor h k (.expose (.fork p q) 0))⟩

theorem par : Provable (single (dual (Tree.tensor a b)) + Γ) ↔
    Provable (single (dual a) + (single (dual b) + Γ)) := by
  constructor
  · intro d; rw [← assoc]; exact ((ident a).tensor (ident b)).cut d
  · rintro ⟨p,h⟩
    exact ⟨.fork p .leaf,.intro (.par (h.add (single .leaf) 0) (.expose (.fork ..) 0))⟩

theorem inject (f : K → Tree K) (i : K) :
    Provable (single (sum f) + single (dual (f i))) := by
  obtain ⟨p,h⟩ := ident (f i)
  exact ⟨.choose (fun _ => p),.intro (.sum f i h (.expose (.choose (fun _ => p) i) 0))⟩

theorem all (f : K → Tree K) (h : ∀ i, Provable (single (dual (f i)) + Γ)) :
    Provable (single (dual (sum f)) + Γ) := by
  let r i := (h i).choose
  exact ⟨.choose r,.intro (.all f (fun i => (h i).choose_spec) (fun i => .expose (.choose r i) 0))⟩

theorem consistent : ¬ Provable (0 : Context K) := by
  have nonempty {p : Budget K} {X : Context K} (d : Derives p X) : ∃ a, 0 < X.count a := by
    induction d using Derives.rec (motive_2 := fun _ _ _ _ => True) with
    | pad _ _ ih => exact ih
    | ident | intro => exact ⟨_, show 0 < (single _ + _).count _ by rw [count_add,count_single]; omega⟩
    | _ => trivial
  rintro ⟨_,d⟩
  obtain ⟨_,h⟩ := nonempty d
  exact Nat.lt_irrefl _ h

end Provable
end Tree
end CK.Coefficients
