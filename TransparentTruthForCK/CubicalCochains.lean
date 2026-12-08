import Std

namespace CK.Cubical

/-- A mod-two cochain assigns a Boolean value to each ordered list of vertices. -/
abbrev Cochain (V : Type) := List V → Bool

/-- Evaluate on all faces obtained by deleting one vertex. -/
def delta (f : Cochain V) : List V → Bool
  | [] => false
  | v :: vs => (f vs) ^^ delta (fun s => f (v :: s)) vs

private theorem exchange_xor (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem delta_add (f g : Cochain V) (s : List V) :
    delta (fun vs => f vs ^^ g vs) s = (delta f s ^^ delta g s) := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih => simp only [delta,ih]; exact exchange_xor _ _ _ _

theorem delta_delta (f : Cochain V) (s : List V) : delta (delta f) s = false := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    change (delta f s ^^ delta (fun vs => f vs ^^ delta (fun ws => f (a::ws)) vs) s) = false
    rw [delta_add,ih]; cases delta f s <;> rfl

theorem delta_map (h : U → V) (f : Cochain V) (s : List U) :
    delta f (s.map h) = delta (fun vs => f (vs.map h)) s := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons,delta,ih]

/-- Triangulate the prism on a simplex by switching from the lower to the upper
copy at each successive vertex. -/
def prism (lo hi : U → V) (f : Cochain V) : List U → Bool
  | [] => false
  | v :: vs => f (lo v :: hi v :: vs.map hi) ^^ prism lo hi (fun s => f (lo v :: s)) vs

theorem prism_add (lo hi : U → V) (f g : Cochain V) (s : List U) :
    prism lo hi (fun vs => f vs ^^ g vs) s = (prism lo hi f s ^^ prism lo hi g s) := by
  induction s generalizing f g with
  | nil => rfl
  | cons a s ih => simp only [prism,ih]; exact exchange_xor _ _ _ _

theorem prism_source (lo hi : U → V) (h : T → U) (f : Cochain V) (s : List T) :
    prism lo hi f (s.map h) = prism (lo ∘ h) (hi ∘ h) f s := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih => simp only [List.map_cons,prism,List.map_map,ih,Function.comp_apply]

theorem prism_target (lo hi : U → V) (h : V → T) (f : Cochain T) (s : List U) :
    prism lo hi (fun vs => f (vs.map h)) s = prism (h ∘ lo) (h ∘ hi) f s := by
  induction s generalizing f with
  | nil => rfl
  | cons a s ih =>
    simp only [prism,List.map_cons,List.map_map,Function.comp_apply]
    exact congrArg (_ ^^ ·) (ih (fun vs => f (h (lo a)::vs)))

/-- The interior faces occur twice and cancel. -/
theorem prism_boundary (lo hi : U → V) (f : Cochain V) (s : List U) :
    prism lo hi (delta f) s = (f (s.map lo) ^^ f (s.map hi) ^^ delta (prism lo hi f) s) := by
  induction s generalizing f with
  | nil => simp [prism,delta]
  | cons v s ih =>
    let a := lo v
    let b := hi v
    let fa (x : List V) := f (a::x)
    let fab (x : List V) := f (a::b::x)
    change (f (b :: s.map hi) ^^ (fa (s.map hi) ^^ delta fab (s.map hi)) ^^
      prism lo hi (fun xs => f xs ^^ delta fa xs) s) =
      (fa (s.map lo) ^^ f (b :: s.map hi) ^^
      (prism lo hi f s ^^ delta (fun xs => fab (xs.map hi) ^^ prism lo hi fa xs) s))
    rw [prism_add,ih,delta_add,delta_map]
    generalize f (b :: List.map hi s) = x
    generalize fa (List.map lo s) = y
    generalize fa (List.map hi s) = z
    generalize delta (fun vs => fab (vs.map hi)) s = w
    generalize prism lo hi f s = u
    generalize delta (prism lo hi fa) s = t
    cases x <;> cases y <;> cases z <;> cases w <;> cases u <;> cases t <;> rfl

/-- The cup product of the coordinate differences. An ordered simplex contributes
when its successive edges change the corresponding labels. -/
def form : List (V → Bool) → Cochain V
  | [], s => decide (s.length = 1)
  | b :: bs, v :: w :: ws => ((b v ^^ b w) && form bs (w :: ws))
  | _ :: _, _ => false

def primitive (b : V → Bool) (f : Cochain V) : Cochain V
  | [] => false
  | v :: vs => b v && f (v::vs)

private theorem delta_and (flag : Bool) (f : Cochain V) (s : List V) :
    delta (fun vs => flag && f vs) s = (flag && delta f s) := by
  induction s generalizing f with
  | nil => cases flag <;> rfl
  | cons v s ih => simp only [delta,ih]; cases flag <;> simp

private theorem primitive_delta (b : V → Bool) (f : Cochain V) (v w : V) (s : List V) :
    delta (primitive b f) (v::w::s) = (((b v ^^ b w) && f (w::s)) ^^ (b v && delta f (v::w::s))) := by
  change (b w && f (w::s) ^^ delta (fun xs => b v && f (v::xs)) (w::s)) = _
  rw [delta_and]
  simp only [delta]
  generalize b w = bw
  generalize b v = bv
  cases bw <;> cases bv <;> simp [Bool.xor_assoc]

theorem form_closed (bs : List (V → Bool)) (s : List V) : delta (form bs) s = false := by
  induction bs generalizing s with
  | nil =>
    have aux (vs : List V) (p : V) : delta (fun xs => decide ((p::xs).length = 1)) vs = decide (vs.length = 1) := by
      cases vs with
      | nil => rfl
      | cons a vs =>
        have zero (ws : List V) (f : Cochain V) (h : ∀ x, f x = false) : delta f ws = false := by
          induction ws generalizing f with
          | nil => rfl
          | cons x xs ih => rw [delta,h,ih _ (fun _ => h _)]; rfl
        simp only [delta,List.length_cons,Nat.add_one_inj,decide_eq_true_eq]
        rw [zero _ _ (by intro xs; simp)]
        simp
    cases s with
    | nil => rfl
    | cons a s => change (decide (s.length = 1) ^^ delta (fun xs => decide ((a::xs).length = 1)) s) = false
                  rw [aux]; simp
  | cons b bs ih =>
    have eq : form (b::bs) = delta (primitive b (form bs)) := by
      funext vs; cases vs with
      | nil => rfl
      | cons v vs =>
        cases vs with
        | nil => rfl
        | cons w ws => rw [primitive_delta,ih]; simp [form]
    rw [eq,delta_delta]

theorem form_exact (b : V → Bool) (bs : List (V → Bool)) :
    form (b::bs) = delta (primitive b (form bs)) := by
  funext vs; cases vs with
  | nil => rfl
  | cons v vs =>
    cases vs with
    | nil => rfl
    | cons w ws => rw [primitive_delta,form_closed]; simp [form]

theorem form_map (bs : List (V → Bool)) (f : U → V) (s : List U) :
    form bs (s.map f) = form (bs.map (fun b => b ∘ f)) s := by
  induction bs generalizing s with
  | nil => simp [form]
  | cons b bs ih =>
    cases s with
    | nil => rfl
    | cons v s =>
      cases s with
      | nil => rfl
      | cons w ws => simp only [List.map_cons,form,Function.comp_apply]; rw [← List.map_cons,ih]

end CK.Cubical
