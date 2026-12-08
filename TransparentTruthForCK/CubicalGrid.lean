import TransparentTruthForCK.CubicalCochains

namespace CK.Cubical

def Point : Nat → Type | 0 => Unit | n+1 => Nat × Point n
def coordinate : {n : Nat} → Point n → Fin n → Nat
  | 0, _, i => i.elim0
  | _+1, p, i => Fin.cases p.1 (fun j => coordinate p.2 j) i

private def parity (m : Nat) (f : Nat → Bool) : Bool :=
  match m with | 0 => false | k+1 => parity k f ^^ f k

private theorem parity_add (f g : Nat → Bool) (m : Nat) :
    parity m (fun i => f i ^^ g i) = (parity m f ^^ parity m g) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [parity,ih,parity,parity]
    cases parity k f <;> cases parity k g <;> cases f k <;> cases g k <;> rfl

private theorem telescopes (f : Nat → Bool) (m : Nat) :
    parity m (fun i => f i ^^ f (i+1)) = (f 0 ^^ f m) := by
  induction m with
  | zero => simp [parity]
  | succ k ih => rw [parity,ih]; cases f 0 <;> cases f k <;> cases f (k+1) <;> rfl

private theorem parity_hit {f : Nat → Bool} {m : Nat} (h : parity m f = true) : ∃ i, i < m ∧ f i = true := by
  induction m with
  | zero => contradiction
  | succ k ih =>
    cases eq : f k with
    | true => exact ⟨k,Nat.lt_succ_self _,eq⟩
    | false =>
      obtain ⟨i,lo,hi⟩ := ih (by simpa only [parity,eq,Bool.xor_false] using h)
      exact ⟨i,Nat.lt.step lo,hi⟩

private def layer (k : Nat) (v : Point n) : Point (n+1) := (k,v)

def grid : (n m : Nat) → Cochain (Point n) → Bool
  | 0, _, f => f [()]
  | n+1, m, f => parity m (fun k => grid n m (prism (layer k) (layer (k+1)) f))

private theorem grid_add (n m : Nat) (f g : Cochain (Point n)) :
    grid n m (fun s => f s ^^ g s) = (grid n m f ^^ grid n m g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have add (k : Nat) : prism (layer k) (layer (k+1)) (fun s => f s ^^ g s) =
        fun s => prism (layer k) (layer (k+1)) f s ^^ prism (layer k) (layer (k+1)) g s :=
      funext (prism_add _ _ _ _)
    simp only [grid,add,ih,parity_add]

private theorem prism_hit {f : Cochain V} {lo hi : U → V} {s : List U}
    (h : prism lo hi f s = true) :
    ∃ vs, f vs = true ∧ ∀ w ∈ vs, ∃ v ∈ s, w = lo v ∨ w = hi v := by
  induction s generalizing f with
  | nil => contradiction
  | cons v s ih =>
    let front := lo v :: (v::s).map hi
    cases eq : f front with
    | true =>
      refine ⟨front,eq,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | m
      · exact ⟨v,by simp,Or.inl rfl⟩
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
        exact ⟨x,hx,Or.inr rfl⟩
    | false =>
      change (f front ^^ prism lo hi (fun vs => f (lo v :: vs)) s) = true at h
      obtain ⟨vs,out,origin⟩ := ih (by simpa only [eq,Bool.false_xor] using h)
      refine ⟨lo v :: vs,out,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | m
      · exact ⟨v,by simp,Or.inl rfl⟩
      · obtain ⟨x,hx,y⟩ := origin w m; exact ⟨x,List.mem_cons_of_mem _ hx,y⟩

/-- All vertices of a contributing simplex belong to one unit grid cell. -/
theorem grid_hit {n m : Nat} {f : Cochain (Point n)} (h : grid n m f = true) :
    ∃ (cell : Point n) (vs : List (Point n)), f vs = true ∧
      (∀ i, coordinate cell i < m) ∧
      ∀ x ∈ vs, ∀ i, coordinate cell i ≤ coordinate x i ∧ coordinate x i ≤ coordinate cell i + 1 := by
  induction n with
  | zero => exact ⟨(),[()],h,fun i => i.elim0,fun _ _ i => i.elim0⟩
  | succ n ih =>
    obtain ⟨k,km,hk⟩ := parity_hit h
    obtain ⟨c,vs,out,bounded,within⟩ := ih hk
    obtain ⟨ws,ok,origin⟩ := prism_hit out
    refine ⟨(k,c),ws,ok,Fin.cases km bounded,?_⟩
    intro w hw i
    obtain ⟨v,hv,h⟩ := origin w hw
    rcases h with rfl | rfl
    · exact Fin.cases ⟨Nat.le_refl _,Nat.le_succ _⟩ (fun j => within _ hv j) i
    · exact Fin.cases ⟨Nat.le_succ _,Nat.le_refl _⟩ (fun j => within _ hv j) i

private theorem grid_zero (n m : Nat) (f : Cochain (Point n)) (z : ∀ xs, f xs = false) : grid n m f = false := by
  cases h : grid n m f with
  | false => rfl
  | true => obtain ⟨_,s,hit,_⟩ := grid_hit h; simp [z] at hit

private theorem prism_zero {f : Cochain V} {lo hi : U → V} {s : List U} {P : V → Prop}
    (vanish : ∀ vs, (∀ w ∈ vs, P w) → f vs = false) (both : ∀ v ∈ s, P (lo v) ∧ P (hi v)) :
    prism lo hi f s = false := by
  cases h : prism lo hi f s with
  | false => rfl
  | true =>
    obtain ⟨vs,hit,origin⟩ := prism_hit h
    have miss := vanish vs (by intro w hw; obtain ⟨v,hv,rfl|rfl⟩ := origin w hw
                               · exact (both v hv).1
                               · exact (both v hv).2)
    simp [miss] at hit

private theorem ends {f : Cochain (Point (n+1))}
    (h : ∀ k, grid n m (delta (prism (layer k) (layer (k+1)) f)) = false) :
    grid (n+1) m (delta f) =
      (grid n m (fun vs => f (vs.map (layer 0))) ^^ grid n m (fun vs => f (vs.map (layer m)))) := by
  change parity m _ = _
  have bd (k : Nat) : prism (layer k) (layer (k+1)) (delta f) = fun s =>
      (f (s.map (layer k)) ^^ f (s.map (layer (k+1))) ^^ delta (prism (layer k) (layer (k+1)) f) s) :=
    funext (prism_boundary _ _ f)
  simp only [bd,grid_add,h,Bool.xor_false]
  exact telescopes (fun k => grid n m (fun vs => f (vs.map (layer k)))) m

private theorem boundary_zero (n m : Nat) (f : Cochain (Point n)) (nil : f [] = false)
    (faces : ∀ (i : Fin n) k, k = 0 ∨ k = m → ∀ vs,
      (∀ x ∈ vs, coordinate x i = k) → f vs = false) : grid n m (delta f) = false := by
  induction n with
  | zero => exact (by simpa only [grid,delta,Bool.xor_false] using nil)
  | succ n ih =>
    rw [ends]
    · have side (k) (hk : k = 0 ∨ k = m) : grid n m (fun vs => f (vs.map (layer k))) = false := by
        apply grid_zero; intro vs; apply faces 0 k hk
        intro x hx; obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx; rfl
      rw [side 0 (Or.inl rfl),side m (Or.inr rfl)]; rfl
    · intro k
      apply ih _ rfl; intro i t ht vs all
      exact prism_zero (P := fun x : Point (n+1) => coordinate x i.succ = t)
        (faces i.succ t ht) (fun v hv => ⟨all v hv,all v hv⟩)

private theorem side_stokes (f : Cochain (Point (n+1))) (m : Nat)
    (faces : ∀ (i : Fin n) k, k = 0 ∨ k = m → ∀ vs,
      (∀ x ∈ vs, coordinate x i.succ = k) → f vs = false) :
    grid (n+1) m (delta f) =
      (grid n m (fun vs => f (vs.map (layer 0))) ^^ grid n m (fun vs => f (vs.map (layer m)))) := by
  apply ends; intro k
  apply boundary_zero _ _ _ rfl; intro i t ht vs all
  exact prism_zero (P := fun x : Point (n+1) => coordinate x i.succ = t)
    (faces i t ht) (fun v hv => ⟨all v hv,all v hv⟩)

private theorem form_constant {bs : List (V → Bool)} {b : V → Bool} (mem : b ∈ bs)
    (s : List V) (k : Bool) (constant : ∀ v ∈ s, b v = k) : form bs s = false := by
  induction bs generalizing s with
  | nil => contradiction
  | cons a bs ih =>
    cases s with
    | nil => rfl
    | cons v s => cases s with
      | nil => rfl
      | cons w ws =>
        rcases List.mem_cons.mp mem with rfl | rest
        · simp [form,constant v (by simp),constant w (by simp)]
        · rw [form,ih rest (w::ws) (fun x m => constant x (List.mem_cons_of_mem _ m)),Bool.and_false]

private theorem map_functions (f : Fin n → A) (g : A → B) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.ofFn_succ,List.map_cons]; rw [ih]

/-- A boundary-preserving binary labelling evaluates to one modulo two. -/
theorem labelled_grid (n m : Nat) (b : Fin n → Point n → Bool)
    (lo : ∀ i x, coordinate x i = 0 → b i x = false)
    (hi : ∀ i x, coordinate x i = m → b i x = true) :
    grid n m (form (List.ofFn b)) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let bs := List.ofFn (fun i : Fin n => b i.succ)
    let f := primitive (b 0) (form bs)
    change grid (n+1) m (form (List.ofFn b)) = true
    rw [List.ofFn_succ,form_exact]
    change grid (n+1) m (delta f) = true
    rw [side_stokes]
    · have low : grid n m (fun vs => f (vs.map (layer 0))) = false := by
        apply grid_zero; intro vs; cases vs with
        | nil => rfl
        | cons x xs => simp only [List.map_cons,f,primitive,lo 0 (layer 0 x) rfl,Bool.false_and]
      rw [low,Bool.false_xor]
      let upper (i : Fin n) (x : Point n) := b i.succ (layer m x)
      have top (vs : List (Point n)) : f (vs.map (layer m)) = form (List.ofFn upper) vs := by
        have formNil (bs' : List (Point n → Bool)) : form bs' [] = false := by cases bs' <;> rfl
        cases vs with
        | nil => exact (formNil _).symm
        | cons x xs =>
          change (b 0 (layer m x) && form bs ((x::xs).map (layer m))) = _
          rw [hi 0 _ rfl,Bool.true_and,form_map]
          simp only [bs,map_functions]; rfl
      simp only [top]
      exact ih upper (fun i x => lo i.succ (layer m x)) (fun i x => hi i.succ (layer m x))
    · intro i k side vs all
      have mem : b i.succ ∈ bs := List.mem_ofFn.mpr ⟨i,rfl⟩
      have zero : form bs vs = false := by
        rcases side with rfl | rfl
        · exact form_constant mem vs false (fun x hx => lo _ x (all x hx))
        · exact form_constant mem vs true (fun x hx => hi _ x (all x hx))
      cases vs with
      | nil => rfl
      | cons v vs => simp only [f,primitive,zero,Bool.and_false]

/-- In one unit cell every coordinate label takes both values. -/
theorem mixed_cell (n m : Nat) (b : Fin n → Point n → Bool)
    (lo : ∀ i x, coordinate x i = 0 → b i x = false)
    (hi : ∀ i x, coordinate x i = m → b i x = true) :
    ∃ (c : Point n), (∀ i, coordinate c i < m) ∧ ∀ i (bit : Bool),
      ∃ x : Point n, b i x = bit ∧ ∀ j, coordinate c j ≤ coordinate x j ∧ coordinate x j ≤ coordinate c j+1 := by
  obtain ⟨c,vs,out,bdd,within⟩ := grid_hit (labelled_grid n m b lo hi)
  refine ⟨c,bdd,?_⟩; intro i bit
  apply Classical.byContradiction; intro no
  have same (x) (hx : x ∈ vs) : b i x = !bit := by
    cases h : b i x <;> cases bit <;> first | rfl | exact (no ⟨x,h,within x hx⟩).elim
  have zero := form_constant (List.mem_ofFn.mpr ⟨i,rfl⟩) vs (!bit) same
  simp [zero] at out

end CK.Cubical
