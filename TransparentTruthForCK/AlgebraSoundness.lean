import TransparentTruthForCK.PrimeFrame

namespace CK

/-- First-order evaluation in a CK algebra. Quantifiers use meets and joins
indexed by the individual domain. Existential distributivity uses the law
that binary meet distributes over these joins. -/
structure AlgebraModel (D L : Type) where
  algebra : ResiduatedLattice L
  invol : ∀ a, algebra.neg (algebra.neg a) = a
  distrib : ∀ a b c, algebra.meet a (algebra.join b c) = algebra.join (algebra.meet a b) (algebra.meet a c)
  inf : (D → L) → L
  sup : (D → L) → L
  glb : ∀ f a, algebra.le a (inf f) ↔ ∀ i, algebra.le a (f i)
  lub : ∀ f a, algebra.le (sup f) a ↔ ∀ i, algebra.le (f i) a
  exDistrib : ∀ a f, algebra.meet a (sup f) = sup (fun i => algebra.meet a (f i))
  arith : Arithmetic D
  pred : Nat → List D → L
  equal : D → D → L
  truth : D → L

namespace AlgebraModel
variable (M : AlgebraModel D L)
def value (M : AlgebraModel D L) : Formula n → Env D n → L
  | .atom p ts,ρ => M.pred p (ts.map (Term.eval M.arith ρ))
  | .equal t u,ρ => M.equal (t.eval M.arith ρ) (u.eval M.arith ρ)
  | .truth t,ρ => M.truth (t.eval M.arith ρ)
  | .top,_ => M.algebra.one
  | .bot,_ => M.algebra.zero
  | .conj a b,ρ => M.algebra.meet (M.value a ρ) (M.value b ρ)
  | .disj a b,ρ => M.algebra.join (M.value a ρ) (M.value b ρ)
  | .impl a b,ρ => M.algebra.arrow (M.value a ρ) (M.value b ρ)
  | .all a,ρ => M.inf (fun d => M.value a (extend d ρ))
  | .ex a,ρ => M.sup (fun d => M.value a (extend d ρ))

theorem subst (a : Formula n) (σ : Fin n → Term m) (ρ : Env D m) :
    M.value (a.subst σ) ρ = M.value a (fun i => (σ i).eval M.arith ρ) := by
  induction a generalizing m <;> simp_all [Formula.subst,value,List.map_map,Function.comp_def]

theorem weaken (a : Formula n) (d : D) (ρ : Env D n) :
    M.value a.weaken (extend d ρ) = M.value a ρ := M.subst a _ _

theorem inst (a : Formula (n+1)) (t : Term n) (ρ : Env D n) :
    M.value (a.inst t) ρ = M.value a (extend (t.eval M.arith ρ) ρ) := by
  rw [Formula.inst,M.subst]
  exact congrArg (M.value a) (funext fun i => Fin.cases rfl (fun _ => rfl) i)

def context (M : AlgebraModel D L) (ρ : Env D n) : List (Formula n) → L
  | [] => M.algebra.one
  | a :: xs => M.algebra.tensor (M.value a ρ) (M.context ρ xs)

theorem append (ρ : Env D n) (xs ys : List (Formula n)) :
    M.context ρ (xs ++ ys) = M.algebra.tensor (M.context ρ xs) (M.context ρ ys) := by
  induction xs with
  | nil => exact (M.algebra.unit _).symm
  | cons a xs ih => simp only [List.cons_append,context,ih,M.algebra.assoc]

theorem perm (ρ : Env D n) {xs ys : List (Formula n)} (h : xs.Perm ys) : M.context ρ xs = M.context ρ ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [context,ih]
  | swap a b xs => simp only [context,← M.algebra.assoc]; rw [M.algebra.comm (M.value b ρ) (M.value a ρ)]
  | trans _ _ h k => exact h.trans k

theorem context_weaken (ρ : Env D n) (d : D) (xs : List (Formula n)) :
    M.context (extend d ρ) (xs.map Formula.weaken) = M.context ρ xs := by
  induction xs <;> simp_all [context,M.weaken]

theorem sound {Δ : List (Formula n)} {a : Formula n} (proof : Deriv Δ a) :
    ∀ ρ, M.algebra.le (M.context ρ Δ) (M.value a ρ) := by
  let B := M.algebra
  induction proof with
  | ident => intro ρ; simp only [context,M.algebra.comm _ M.algebra.one,M.algebra.unit]; exact B.refl _
  | exchange p _ ih => intro ρ; rw [← M.perm ρ p]; exact ih ρ
  | weak _ ih =>
    intro ρ; exact B.trans (B.mono (B.greatest _) (B.refl _)) (by rw [B.unit]; exact ih ρ)
  | cut _ _ l r =>
    intro ρ; rw [M.append]; exact B.trans (B.mono (l ρ) (B.refl _)) (r ρ)
  | impI _ ih => intro ρ; exact B.resid.mp (ih ρ)
  | mp _ _ l r =>
    intro ρ; rw [M.append,M.algebra.comm]; exact B.trans (B.mono (r ρ) (l ρ)) (B.resid.mpr (B.refl _))
  | dne _ ih =>
    intro ρ; have h := ih ρ
    change B.le _ (B.neg (B.neg _)) at h
    rwa [M.invol] at h
  | andI _ _ l r => intro ρ; exact B.glb.mpr ⟨l ρ,r ρ⟩
  | andL _ ih => intro ρ; exact (B.glb.mp (ih ρ)).1
  | andR _ ih => intro ρ; exact (B.glb.mp (ih ρ)).2
  | orL _ ih => intro ρ; exact B.trans (ih ρ) (B.join_left ..)
  | orR _ ih => intro ρ; exact B.trans (ih ρ) (B.join_right ..)
  | orE _ _ l r =>
    intro ρ
    simp only [context,value,M.algebra.comm (M.algebra.join _ _),M.algebra.tensor_join]
    exact B.lub.mpr ⟨by rw [B.comm]; exact l ρ,by rw [B.comm]; exact r ρ⟩
  | topI => intro _; exact B.refl _
  | botE _ ih => intro ρ; exact B.trans (ih ρ) (B.least _)
  | distrib _ ih =>
    intro ρ; have h := ih ρ; simp only [value,M.distrib] at h; exact h
  | allI _ ih =>
    intro ρ; apply (M.glb ..).mpr; intro d
    simpa only [M.context_weaken] using ih (extend d ρ)
  | allE _ t ih =>
    intro ρ; rw [M.inst]; exact (M.glb ..).mp (ih ρ) _
  | @exI n Δ a t _ ih =>
    intro ρ; have h := ih ρ; rw [M.inst] at h
    exact B.trans h ((M.lub (fun d => M.value a (extend d ρ)) _).mp (B.refl _) (t.eval M.arith ρ))
  | @exE n c Δ a _ ih =>
    intro ρ
    change B.le (B.tensor (M.sup _) _) _
    rw [B.comm,B.resid]
    apply (M.lub ..).mpr; intro d
    apply B.resid.mp
    rw [B.comm]
    simpa only [context,M.context_weaken,M.weaken] using ih (extend d ρ)
  | exDistrib _ ih =>
    intro ρ; have h := ih ρ
    simpa only [value,M.exDistrib,M.weaken] using h

theorem entails_sound {Γ : Formula n → Prop} {a : Formula n} (h : Entails Γ a) (ρ : Env D n)
    (yes : ∀ b, Γ b → M.value b ρ = M.algebra.one) : M.value a ρ = M.algebra.one := by
  obtain ⟨xs,sub,pr⟩ := h
  have all : M.context ρ xs = M.algebra.one := by
    clear pr
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [context,yes x (sub x (by simp)),M.algebra.unit]
      exact ih (fun y m => sub y (List.mem_cons_of_mem _ m))
  exact M.algebra.antisymm (M.algebra.greatest _) (all ▸ M.sound pr ρ)

end AlgebraModel
end CK
