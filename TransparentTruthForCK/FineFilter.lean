import TransparentTruthForCK.PrimeFilter

namespace CK.Dyadic

private def powerset (A : Type) : PositiveAlgebra (Region A) where
  zero := empty
  one := full
  meet := inter
  join := union
  tensor := inter
  arrow p q x := p x → q x
  infimum f x := ∀ i, f i x
  supremum f x := ∃ i, f i x
  le := Sub
  refl _ _ := id
  trans h k x v := k x (h x v)
  antisymm h k := region_ext fun x => ⟨h x,k x⟩
  least _ _ := False.elim
  greatest _ _ _ := trivial
  unit _ := region_ext fun _ => ⟨And.right,fun h => ⟨trivial,h⟩⟩
  comm _ _ := region_ext fun _ => and_comm
  assoc _ _ _ := region_ext fun _ => and_assoc
  mono h k x p := ⟨h x p.1,k x p.2⟩
  resid := ⟨fun h x b a => h x ⟨a,b⟩,fun h x p => h x p.2 p.1⟩
  glb := ⟨fun h => ⟨fun x p => (h x p).1,fun x p => (h x p).2⟩,fun h x p => ⟨h.1 x p,h.2 x p⟩⟩
  lub := ⟨fun h => ⟨fun x p => h x (.inl p),fun x p => h x (.inr p)⟩,fun h x p => p.elim (h.1 x) (h.2 x)⟩
  countableGlb := ⟨fun h i x p => h x p i,fun h x p i => h i x p⟩
  countableLub := ⟨fun h i x p => h x ⟨i,p⟩,fun h x ⟨i,p⟩ => h i x p⟩

abbrev Test (I : Type) := List I × Nat

/-- A set contains a tail when it contains every test that includes a fixed
finite set of equations and reaches at least a fixed precision. -/
def Tail (p : Region (Test I)) := ∃ (l : List I) (n : Nat), ∀ t : Test I,
  (∀ i ∈ l, i ∈ t.1) → n ≤ t.2 → p t

structure FineFilter (I : Type) where
  large : Region (Test I) → Prop
  tail : ∀ p, Tail p → large p
  up : ∀ {p q}, Sub p q → large p → large q
  both : ∀ {p q}, large p → large q → large (inter p q)
  split : ∀ {p q}, large (union p q) → large p ∨ large q
  proper : ¬ large empty

theorem fineFilter_exists (I : Type) : Nonempty (FineFilter I) := by
  let B := powerset (Test I)
  have filt : B.Filter Tail := by
    refine ⟨⟨[],0,fun _ _ _ => trivial⟩,?_,?_⟩
    · rintro p q pq ⟨l,n,h⟩; exact ⟨l,n,fun t hl hn => pq t (h t hl hn)⟩
    · rintro p q ⟨l,n,h⟩ ⟨l',m,k⟩
      exact ⟨l++l',max n m,fun t sub ge => ⟨h t (fun i hi => sub i (List.mem_append_left _ hi))
          (Nat.le_trans (Nat.le_max_left ..) ge),k t (fun i hi => sub i (List.mem_append_right _ hi))
          (Nat.le_trans (Nat.le_max_right ..) ge)⟩⟩
  obtain ⟨F,ft,_⟩ := B.separate (fun _ _ _ => region_ext fun _ => and_or_left)
    filt (B.principalIdeal B.zero) (fun p ⟨l,n,h⟩ le => le (l,n) (h (l,n) (fun _ h => h) (Nat.le_refl _)))
  exact ⟨⟨F.carrier,ft,F.filter.up,F.filter.meet,F.prime _ _,F.proper⟩⟩

namespace FineFilter
variable (F : FineFilter I)

theorem always (p : Region (Test I)) (h : ∀ u, p u) : F.large p :=
  F.tail p ⟨[],0,fun u _ _ => h u⟩

theorem witness {p : Region (Test I)} (h : F.large p) : ∃ u, p u := by
  apply Classical.byContradiction; intro no
  exact F.proper (F.up (q := empty) (fun t ht => no ⟨t,ht⟩) h)

theorem value_exists (f : Test I → Nat) (m : Nat) (hm : F.large (fun t => f t ≤ m)) :
    ∃ k, k ≤ m ∧ F.large (fun t => f t = k) := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,F.up (fun t (h : f t ≤ 0) => Nat.eq_zero_of_le_zero h) hm⟩
  | succ m ih =>
    have cases' := F.up (q := union (fun t => f t ≤ m) (fun t => f t = m+1))
      (fun t (h : f t ≤ m+1) => show f t ≤ m ∨ f t = m+1 by omega) hm
    rcases F.split cases' with lo | hi
    · obtain ⟨k,hk,l⟩ := ih lo; exact ⟨k,Nat.le.step hk,l⟩
    · exact ⟨m+1,Nat.le_refl _,hi⟩

end FineFilter
end CK.Dyadic
