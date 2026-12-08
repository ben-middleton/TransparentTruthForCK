import TransparentTruthForCK.CompleteBounds

namespace CK.Cantor
open Bounds

/-- The first length bits specify a basic clopen of Cantor space. -/
structure Word where
  length : Nat
  bit : Nat → Bool

def Ext (s t : Word) := s.length ≤ t.length ∧ ∀ i, i < s.length → t.bit i = s.bit i
theorem Ext.refl (s : Word) : Ext s s := ⟨Nat.le_refl _,fun _ _ => rfl⟩
theorem Ext.trans {s t u : Word} (h : Ext s t) (k : Ext t u) : Ext s u :=
  ⟨Nat.le_trans h.1 k.1,fun i lt => (k.2 i (Nat.lt_of_lt_of_le lt h.1)).trans (h.2 i lt)⟩

def Dense (p : Word → Prop) (s : Word) := ∀ t, Ext s t → ∃ u, Ext t u ∧ p u

/-- A regular open is determined by the basic clopens it contains. -/
structure Open where
  holds : Word → Prop
  up : ∀ {s t}, Ext s t → holds s → holds t
  regular : ∀ s, Dense holds s → holds s

@[ext] theorem Open.ext {a b : Open} (h : ∀ s, a.holds s ↔ b.holds s) : a = b := by
  cases a; cases b; congr; exact funext fun s => propext (h s)

instance : Complete Open where
  le a b := ∀ s, a.holds s → b.holds s
  refl _ _ := id
  trans h k s := k s ∘ h s
  antisymm h k := Open.ext fun s => ⟨h s,k s⟩
  inf f := ⟨fun s => ∀ i, (f i).holds s,fun h hs i => (f i).up h (hs i),fun s h i =>
    (f i).regular s fun t st => by obtain ⟨u,tu,hu⟩ := h t st; exact ⟨u,tu,hu i⟩⟩
  sup f := ⟨Dense (fun u => ∃ i, (f i).holds u),fun h hs v tv => hs v (h.trans tv),
    fun s h t st => by obtain ⟨u,tu,hu⟩ := h t st; obtain ⟨v,uv,hv⟩ := hu u (.refl _); exact ⟨v,tu.trans uv,hv⟩⟩
  glb _ _ := ⟨fun h i s hs => h s hs i,fun h s hs i => h i s hs⟩
  lub f a := ⟨fun h i s hs => h s fun t st => ⟨t,.refl _,i,(f i).up st hs⟩,
    fun h s hs => a.regular s fun t st => by
      obtain ⟨u,tu,i,hu⟩ := hs t st
      exact ⟨u,tu,h i u hu⟩⟩

@[simp] theorem holds_meet (a b : Open) (s : Word) : (meet a b).holds s ↔ a.holds s ∧ b.holds s :=
  ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i <;> first | exact h.1 | exact h.2⟩

theorem holds_join (a b : Open) (s : Word) :
    (join a b).holds s ↔ Dense (fun u => a.holds u ∨ b.holds u) s := by
  constructor
  · intro h t st; obtain ⟨u,tu,i,hu⟩ := h t st
    exact ⟨u,tu,by cases i <;> first | exact Or.inl hu | exact Or.inr hu⟩
  · intro h t st; obtain ⟨u,tu,hu⟩ := h t st
    exact ⟨u,tu,hu.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)⟩

instance : Distributed Open where
  meet_sup := by
    intro I a f
    apply Open.ext; intro s; rw [holds_meet]
    constructor
    · rintro ⟨ha,hs⟩ t st
      obtain ⟨u,tu,i,hu⟩ := hs t st
      exact ⟨u,tu,i,(holds_meet ..).mpr ⟨a.up (st.trans tu) ha,hu⟩⟩
    · intro h
      constructor
      · apply a.regular; intro t st
        obtain ⟨u,tu,i,hu⟩ := h t st
        exact ⟨u,tu,((holds_meet ..).mp hu).1⟩
      · intro t st; obtain ⟨u,tu,i,hu⟩ := h t st
        exact ⟨u,tu,i,((holds_meet ..).mp hu).2⟩
  join_inf := by
    intro I a f
    apply Open.ext; intro s
    rw [holds_join]
    constructor
    · intro h i; apply (holds_join ..).mpr; intro t st
      obtain ⟨u,tu,h⟩ := h t st
      exact ⟨u,tu,h.imp_right (fun hall => hall i)⟩
    · intro all t st
      by_cases h : ∃ u, Ext t u ∧ a.holds u
      · obtain ⟨u,tu,hu⟩ := h; exact ⟨u,tu,Or.inl hu⟩
      · refine ⟨t,.refl _,Or.inr (fun i => (f i).regular t ?_)⟩
        intro v tv
        obtain ⟨u,vu,hu⟩ := (holds_join ..).mp (all i) v (st.trans tv)
        exact ⟨u,vu,hu.resolve_left (fun au => h ⟨u,tv.trans vu,au⟩)⟩

def extendBit (s : Word) (n : Nat) (b : Bool) : Word :=
  ⟨max s.length (n+1),fun i => if i < s.length then s.bit i else b⟩

theorem extendsBit (s : Word) (n : Nat) (b : Bool) : Ext s (extendBit s n b) :=
  ⟨Nat.le_max_left ..,fun _ h => if_pos h⟩

def cylinder (n : Nat) (b : Bool) : Open where
  holds s := n < s.length ∧ s.bit n = b
  up h hs := ⟨Nat.lt_of_lt_of_le hs.1 h.1,(h.2 n hs.1).trans hs.2⟩
  regular s h := by
    by_cases inside : n < s.length
    · obtain ⟨t,st,_,ht⟩ := h s (.refl _)
      exact ⟨inside,(st.2 n inside).symm.trans ht⟩
    · let t := extendBit s n (!b)
      obtain ⟨u,tu,_,hu⟩ := h t (extendsBit ..)
      have lt : n < t.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right ..)
      have eq := (tu.2 n lt).symm.trans hu
      simp [t,extendBit,inside] at eq

theorem cylinders_cover (n : Nat) : join (cylinder n false) (cylinder n true) = top := by
  apply Complete.antisymm (greatest _)
  intro s _
  apply (holds_join ..).mpr; intro t _
  let u := extendBit t n false
  have lt : n < u.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right ..)
  exact ⟨u,extendsBit ..,by cases h : u.bit n <;> first | exact Or.inl ⟨lt,h⟩ | exact Or.inr ⟨lt,h⟩⟩

def occupied (a : Open) := ∃ s, a.holds s

@[simp] theorem occupied_sup (f : I → Open) : occupied (sup f) ↔ ∃ i, occupied (f i) := by
  constructor
  · rintro ⟨s,h⟩; obtain ⟨t,_,i,ht⟩ := h s (.refl _); exact ⟨i,t,ht⟩
  · rintro ⟨i,s,h⟩; exact ⟨s,below_sup f i s h⟩

@[simp] theorem not_occupied_bot : ¬ occupied bot := by
  intro h
  obtain ⟨i,_⟩ := (occupied_sup _).mp h
  exact i.elim

theorem occupied_top : occupied top := ⟨⟨0,fun _ => false⟩,fun i => i.elim⟩

theorem opposite_zero (n : Nat) (b : Bool) : meet (cylinder n b) (cylinder n (!b)) = bot := by
  apply Complete.antisymm _ (least _)
  intro s h
  obtain ⟨l,r⟩ := (holds_meet ..).mp h
  have eq := l.2.symm.trans r.2
  cases b <;> contradiction

/-- Nonempty opens contain points that disagree at some common coordinate. -/
theorem mismatch (a b : Open) (ha : occupied a) (hb : occupied b) :
    ∃ n i, occupied (meet a (cylinder n i)) ∧ occupied (meet b (cylinder n (!i))) := by
  obtain ⟨s,hs⟩ := ha; obtain ⟨t,ht⟩ := hb
  let n := max s.length t.length
  have choose (u : Word) (bound : u.length ≤ n) (c : Bool) :
      (cylinder n c).holds (extendBit u n c) := by
    exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right ..),if_neg (Nat.not_lt_of_ge bound)⟩
  exact ⟨n,false,⟨_,(holds_meet ..).mpr ⟨a.up (extendsBit s n false) hs,choose s (Nat.le_max_left ..) false⟩⟩,
    ⟨_,(holds_meet ..).mpr ⟨b.up (extendsBit t n true) ht,choose t (Nat.le_max_right ..) true⟩⟩⟩

end CK.Cantor
