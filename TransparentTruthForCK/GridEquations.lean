import TransparentTruthForCK.FineFilter
import TransparentTruthForCK.IntervalScalars
import TransparentTruthForCK.CubicalGrid

namespace CK.Dyadic

inductive Polynomial (I : Type) where
  | lit : Approx → Polynomial I
  | read : I → Polynomial I
  | mul : Polynomial I → Polynomial I → Polynomial I
  | imp : Polynomial I → Polynomial I → Polynomial I

namespace Polynomial
def eval (p : Polynomial I) (s : I → Approx) : Approx :=
  match p with
  | .lit x => x
  | .read i => s i
  | .mul f g => (f.eval s).mul (g.eval s)
  | .imp f g => (f.eval s).imp (g.eval s)

def onGrid (p : Polynomial I) (n : Nat) (s : I → Nat) : Nat :=
  match p with
  | .lit x => x.atLevel n
  | .read i => s i
  | .mul f g => product (scale n) (f.onGrid n s) (g.onGrid n s)
  | .imp f g => residual (scale n) (f.onGrid n s) (g.onGrid n s)

theorem eval_level (p : Polynomial I) (n : Nat) (s : I → Approx) :
    (p.eval s).atLevel n = p.onGrid n (fun i => (s i).atLevel n) := by
  induction p <;> simp_all [eval,onGrid,Approx.mul,Approx.imp]

theorem capped (p : Polynomial I) (n) (s : I → Nat) (h : ∀ i, s i ≤ scale n) : p.onGrid n s ≤ scale n := by
  induction p with
  | lit t => exact t.capped _
  | read i => exact h i
  | mul a b ha hb => simp only [onGrid,product]; omega
  | imp => exact Nat.min_le_left _ _

noncomputable def cost : Polynomial I → Nat
  | .lit a => a.regular.choose
  | .read _ => 1
  | .mul a b | .imp a b => a.cost+b.cost

theorem local_bound (p : Polynomial I) {s t : I → Nat} (n) (h : ∀ i, Near (s i) (t i) 1) :
    Near (p.onGrid n s) (p.onGrid n t) p.cost := by
  induction p with
  | lit a => constructor <;> exact Nat.le_add_right _ _
  | read i => exact h i
  | mul _ _ ha hb => exact product_near _ ha hb
  | imp _ _ ha hb => exact residual_near _ ha hb

theorem doubling (p : Polynomial I) {s t : I → Nat} (n) (h : ∀ i, Near (t i) (2*s i) 1) :
    Near (p.onGrid (n+1) t) (2*p.onGrid n s) p.cost := by
  induction p with
  | lit a => exact a.regular.choose_spec n
  | read i => exact h i
  | mul _ _ ha hb => simpa only [onGrid,scale,← product_double] using product_near (2*scale n) ha hb
  | imp _ _ ha hb => simpa only [onGrid,scale,← residual_double] using residual_near (2*scale n) ha hb

theorem represents {f : (I → Interval) → Interval} (h : Coefficients.ScalarExpression scalars I f) :
    ∃ p : Polynomial I, ∀ s : I → Approx, point (p.eval s) = f (fun i => point (s i)) := by
  induction h with
  | lit x => exact ⟨.lit (sample x),fun _ => point_sample x⟩
  | read i => exact ⟨.read i,fun _ => rfl⟩
  | mul _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
    exact ⟨.mul p q,fun s => by change times (point (p.eval s)) (point (q.eval s)) = _; rw [hp,hq]; rfl⟩
  | imp _ _ hf hg =>
    obtain ⟨p,hp⟩ := hf; obtain ⟨q,hq⟩ := hg
    exact ⟨.imp p q,fun s => by change implies (point (p.eval s)) (point (q.eval s)) = _; rw [hp,hq]; rfl⟩
end Polynomial

/-- Only equations whose left sides belong to the finite list are imposed. -/
def Fits (sys : I → Polynomial I) (l : List I) (n : Nat) (v : I → Nat) :=
  (∀ i, v i ≤ scale n) ∧ ∀ i ∈ l, Near (v i) ((sys i).onGrid n v) ((sys i).cost+1)

private noncomputable def values (l : List I) (m : Nat) (u : Cubical.Point l.length) (i : I) : Nat := by
  classical
  exact if h : ∃ j : Fin l.length, l.get j = i then min m (Cubical.coordinate u h.choose) else 0

private theorem values_cap (l : List I) (m : Nat) (u : Cubical.Point l.length) (i : I) :
    values l m u i ≤ m := by classical unfold values; split <;> omega

theorem finite_grid (sys : I → Polynomial I) (l : List I) (n : Nat) : ∃ v, Fits sys l n v := by
  classical
  let m := scale n
  let body (j : Fin l.length) (u : Cubical.Point l.length) := (sys (l.get j)).onGrid n (values l m u)
  let label (j : Fin l.length) (u : Cubical.Point l.length) :=
    if Cubical.coordinate u j = 0 then false else decide (Cubical.coordinate u j = m ∨ body j u ≤ Cubical.coordinate u j)
  have lo (j u) (h : Cubical.coordinate u j = 0) : label j u = false := by simp [label,h]
  have hi (j u) (h : Cubical.coordinate u j = m) : label j u = true := by
    have pos := scale_pos n; simp [label,h,m,Nat.ne_of_gt pos]
  obtain ⟨c,cap,bits⟩ := Cubical.mixed_cell _ m label lo hi
  refine ⟨values l m c,values_cap _ _ _,?_⟩
  intro i mem
  have h : ∃ j : Fin l.length, l.get j = i := List.mem_iff_get.mp mem
  let j := h.choose
  have ij : l.get j = i := h.choose_spec
  have value : values l m c i = Cubical.coordinate c j := by
    simp only [values,dif_pos h,Nat.min_eq_right (Nat.le_of_lt (cap j)),j]
  have close (x : Cubical.Point l.length)
      (bounds : ∀ j, Cubical.coordinate c j ≤ Cubical.coordinate x j ∧ Cubical.coordinate x j ≤ Cubical.coordinate c j+1) :
      Near (body j c) (body j x) (sys i).cost := by
    unfold body; rw [ij]; apply Polynomial.local_bound
    intro k; unfold values; split
    · next ex => have := bounds ex.choose; unfold Near; omega
    · exact ⟨by decide,by decide⟩
  obtain ⟨x,hx,xb⟩ := bits j false
  obtain ⟨y,hy,yb⟩ := bits j true
  have up : Cubical.coordinate x j ≤ body j x := by
    unfold label at hx; split at hx
    · omega
    · simp only [decide_eq_false_iff_not,not_or] at hx; omega
  have down : body j y ≤ Cubical.coordinate y j := by
    unfold label at hy; split at hy
    · contradiction
    · simp only [decide_eq_true_eq] at hy
      exact hy.elim (fun eq => eq ▸ (sys _).capped n _ (values_cap _ _ _)) id
  obtain ⟨_,_⟩ := close x xb; obtain ⟨_,_⟩ := close y yb
  have := xb j; have := yb j
  rw [value,← ij]; change Near _ (body j c) _
  rw [ij]; unfold Near; omega

theorem halve {sys : I → Polynomial I} {l n v} (h : Fits sys l (n+1) v) :
    Fits sys l n (fun i => v i / 2) := by
  have step i : Near (v i) (2*(v i/2)) 1 := by unfold Near; omega
  constructor
  · intro i; have cap := h.1 i; rw [scale] at cap; dsimp only; omega
  · intro i hi
    obtain ⟨a,b⟩ := h.2 i hi
    obtain ⟨c,d⟩ := (sys i).doubling n step
    unfold Near; dsimp only; omega

theorem tower (sys : I → Polynomial I) (l : List I) (N : Nat) :
    ∃ v : Nat → I → Nat, (∀ n, n ≤ N → Fits sys l n (v n)) ∧
      ∀ n, n < N → ∀ i, Near (v (n+1) i) (2*v n i) 1 := by
  obtain ⟨v,h⟩ := finite_grid sys l N
  suffices H : ∀ (N : Nat) (v : I → Nat), Fits sys l N v → ∃ w : Nat → I → Nat,
      w N = v ∧ (∀ n, n ≤ N → Fits sys l n (w n)) ∧
        ∀ n, n < N → ∀ i, Near (w (n+1) i) (2*w n i) 1 by
    obtain ⟨w,_,hw⟩ := H N v h; exact ⟨w,hw⟩
  intro N; induction N with
  | zero => intro v h; exact ⟨fun _ => v,rfl,fun n le => (Nat.eq_zero_of_le_zero le) ▸ h,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
  | succ N ih =>
    intro v h
    obtain ⟨w,eq,valid,regular⟩ := ih _ (halve h)
    let q (n : Nat) := if n = N+1 then v else w n
    refine ⟨q,by simp [q],?_,?_⟩
    · intro n le; by_cases same : n = N+1
      · simpa [same,q] using h
      · simpa only [q,if_neg same] using valid n (by omega)
    · intro n lt i; by_cases same : n = N
      · subst n; change Near (q (N+1) i) (2*q N i) 1
        simp only [q,if_pos rfl,Nat.ne_of_lt (Nat.lt_succ_self N),if_false,eq]
        unfold Near; omega
      · have l : n < N := by omega
        simpa only [q,if_neg (show n+1 ≠ N+1 by omega),if_neg (show n ≠ N+1 by omega)] using regular n l i


private theorem large_evaluation (F : FineFilter I) (p : Polynomial I) (n : Nat)
    (v : I → Nat) (w : Test I → I → Nat) (matchVars : ∀ i, F.large (fun t => w t i = v i)) :
    F.large (fun t => p.onGrid n (w t) = p.onGrid n v) := by
  induction p with
  | lit x => exact F.always _ (fun _ => rfl)
  | read i => exact matchVars i
  | mul a b ha hb =>
    apply F.up _ (F.both ha hb)
    rintro t ⟨aa,bb⟩; simp only [Polynomial.onGrid,aa,bb]
  | imp a b ha hb =>
    apply F.up _ (F.both ha hb)
    rintro t ⟨aa,bb⟩; simp only [Polynomial.onGrid,aa,bb]

/-- Every set-indexed system of finite expressions in scalar constants, variables,
Łukasiewicz product and residual has a simultaneous solution in the dyadic interval.
A fine filter selects the value of each bounded finite-precision observation.
The uniform error bounds identify the two sides in the interval quotient. -/
theorem scalar_solvable : Coefficients.ScalarSolvable scalars := by
  intro I sys formed
  let p (i : I) := (Polynomial.represents (formed i)).choose
  let w (t : Test I) := (tower p t.1 t.2).choose
  have test (t : Test I) := (tower p t.1 t.2).choose_spec
  let F := Classical.choice (fineFilter_exists I)
  have bounded (n : Nat) (i : I) : F.large (fun t => w t n i ≤ scale n) :=
    F.tail _ ⟨[],n,fun t _ le => ((test t).1 n le).1 i⟩
  let obs (i : I) (n : Nat) := (F.value_exists _ _ (bounded n i)).choose
  have bound i n : obs i n ≤ scale n := (F.value_exists _ _ (bounded n i)).choose_spec.1
  have hit i n : F.large (fun t => w t n i = obs i n) := (F.value_exists _ _ (bounded n i)).choose_spec.2
  have regular i n : Near (obs i (n+1)) (2*obs i n) 1 := by
    have step : F.large (fun t => Near (w t (n+1) i) (2*w t n i) 1) :=
      F.tail _ ⟨[],n+1,fun t _ le => (test t).2 n le i⟩
    obtain ⟨t,h1,h2,h3⟩ := F.witness (F.both (hit i (n+1)) (F.both (hit i n) step))
    rwa [h1,h2] at h3
  let s (i : I) : Approx := ⟨obs i,bound i,1,regular i⟩
  refine ⟨fun i => point (s i),fun i => ?_⟩
  have same : point (s i) = point ((p i).eval s) := by
    apply Quotient.sound (s := Approx.setoid)
    apply Approx.eqv
    refine ⟨(p i).cost+1,fun n => ?_⟩
    rw [Polynomial.eval_level]
    have equation : F.large (fun t => Near (w t n i) ((p i).onGrid n (w t n)) ((p i).cost+1)) :=
      F.tail _ ⟨[i],n,fun t sub le => ((test t).1 n le).2 i (sub i (by simp))⟩
    have evalHit := large_evaluation F (p i) n (fun j => obs j n) (fun t => w t n) (fun j => hit j n)
    obtain ⟨t,h1,h2,h3⟩ := F.witness (F.both (hit i n) (F.both evalHit equation))
    rwa [h1,h2] at h3
  exact same.trans ((Polynomial.represents (formed i)).choose_spec s)

end CK.Dyadic
