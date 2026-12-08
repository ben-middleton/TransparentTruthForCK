import TransparentTruthForCK.Pointwise

namespace CK
namespace PointwiseConditional
def A (i : Bool) : Formula 1 := .atom i.toNat [.var 0]
def B (i : Bool) : Formula 1 := .atom (2+i.toNat) [.var 0]
def E : Formula 1 := .atom 4 [.var 0]
def C : Sentence := .atom 5 []
def U : Sentence := .all ((A false).disj (A true))
def V : Sentence := .all ((B false).disj (B true))
def H : Sentence := .ex (((A false).fusion (B true)).disj ((A true).fusion (B false)))
def Q : Sentence := .ex (((E.conj (A false)).fusion (B false)).disj ((E.conj (A true)).fusion (B true)))
def G : Sentence := (U.conj (C.impl (.ex E))).fusion V
def K : Sentence := G.impl (H.disj (C.impl Q))

/-- At an intermediate world, pointwise existence supplies one individual on
which both binary choices can be compared. -/
theorem valid (M : Model D W) (disc : M.topology = Topology.discrete W) (ρ : Env D 0) :
    M.value K ρ M.frame.g := by
  let F := M.frame
  have ex_iff (P : Formula 1) (w : W) :
      M.value (.ex P) ρ w ↔ ∃ d, M.value P (extend d ρ) w := by
    change (exRegion M.topology _) w ↔ _
    simp only [Model.value,disc,exRegion,Topology.discrete_closure]
  apply (F.root_arrow (M.up _ ρ)).mpr
  intro w hw
  change M.value ((U.conj (C.impl (.ex E))).fusion V) ρ w at hw
  rw [M.value_fusion] at hw
  obtain ⟨a,b,ab,⟨au,cond⟩,bv⟩ := hw
  by_cases wh : M.value H ρ w
  · exact Or.inl wh
  apply Or.inr
  intro c z e cc
  obtain ⟨m,ac,mb⟩ := (F.assoc (a := b) (b := a) (c := c)).mp ⟨w,F.swap ab,e⟩
  obtain ⟨d,ed⟩ := (ex_iff E m).mp (cond c m ac cc)
  let s := extend d ρ
  have aChoice : M.value (A false) s a ∨ M.value (A true) s a := M.topology.interior_sub _ a au d
  have bChoice : M.value (B false) s b ∨ M.value (B true) s b := M.topology.interior_sub _ b bv d
  have pair (X Y : Formula 1) {u v t : W} (r : F.edge u v t)
      (hx : M.value X s u) (hy : M.value Y s v) : M.value (X.fusion Y) s t := by
    rw [M.value_fusion]; exact ⟨u,v,r,hx,hy⟩
  have hit (i : Bool) (ai : M.value (A i) s a) (bi : M.value (B i) s b) :
      M.value ((E.conj (A i)).fusion (B i)) s z :=
    pair _ _ (F.swap mb) ⟨ed,M.up _ _ (F.output_left ac) ai⟩ bi
  apply (ex_iff _ z).mpr
  refine ⟨d,?_⟩
  rcases aChoice with a₀ | a₁ <;> rcases bChoice with b₀ | b₁
  · exact Or.inl (hit false a₀ b₀)
  · exact (wh ((ex_iff _ w).mpr ⟨d,Or.inl (pair _ _ ab a₀ b₁)⟩)).elim
  · exact (wh ((ex_iff _ w).mpr ⟨d,Or.inr (pair _ _ ab a₁ b₀)⟩)).elim
  · exact Or.inr (hit true a₁ b₁)

end PointwiseConditional
end CK
