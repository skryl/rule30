import Rule30.DoubleRelayBobbinTrackLatchEdgeSparseLoss

/-! An abstract four-high cycle. Authentic pulses may occur at
arbitrary tick dates satisfying the indicated gaps. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
open Budget (heard Match)
set_option Elab.async false


open TrackChime (adjacent)

def Four (f : Nat → Prop) (a b : Nat) :=
  ∃x y z,adjacent f a x ∧ adjacent f x y ∧ adjacent f y z ∧ adjacent f z b

structure Cycle (lit : Bool) (f : Nat → Prop) (u v : Nat → Nat) : Prop where
  signal : ∀i,Match lit f (u i) (v i)
  through : ∀i,∃x y,adjacent f (v i) x ∧ adjacent f x y ∧ adjacent f y (u (i+1))

variable {g : Nat → Bool} {lit : Bool} {f : Nat → Prop}
    {a b c n start spacing : Nat}
variable {u v : Nat → Nat} {i : Nat}

theorem Four.distance (p : Feed f g start spacing) (h : Four f a b) :
    count g b≤count g a+(g a).toNat+3 := by
  obtain ⟨x,y,z,r,s,t,w⟩ := h
  rw [p.at_edge w,p.at_edge t,p.at_edge s,p.at_edge r]
  have cap (j : Nat) : (g j).toNat≤1 := by cases g j <;> decide
  have := cap x
  have := cap y
  have := cap z
  omega

theorem Four.bound (p : Feed f g start spacing) (h : Four f a b) :
    count g b≤count g a+4 := by
  have := h.distance p
  have : (g a).toNat≤1 := by cases g a <;> decide
  omega

theorem Feed.protect (p : Feed f g start spacing) (space : 8≤spacing)
    (m : ¬heard g a) (q : Four f a b) (r : Four f b c) (l : start≤a) :
    ∀t,a<t → t≤c → f t → heard g t := by
  have dq := q.distance p
  have dr := r.bound p
  rw [Bool.eq_false_iff.mpr m,Bool.toNat_false] at dq
  obtain ⟨_,_,_,x,_⟩ := q
  intro t lo hi h
  apply Classical.byContradiction
  intro miss
  have := p.apart a t l lo x.1 m h miss
  have := mono g hi
  omega

theorem Cycle.inside (z : Cycle lit f u v) (i : Nat) : u i<v i :=
  (z.signal i).1.2.1

theorem Cycle.cross (z : Cycle lit f u v) (i : Nat) : v i<u (i+1) := by
  obtain ⟨_,_,r,s,t⟩ := z.through i
  exact Nat.lt_trans r.2.1 (Nat.lt_trans s.2.1 t.2.1)

theorem Cycle.starts (z : Cycle lit f u v) (i : Nat) : Four f (u i) (u (i+1)) := by
  obtain ⟨x,y,r,s,t⟩ := z.through i
  exact ⟨v i,x,y,(z.signal i).1,r,s,t⟩

theorem Cycle.ends (z : Cycle lit f u v) (i : Nat) : Four f (v i) (v (i+1)) := by
  obtain ⟨x,y,r,s,t⟩ := z.through i
  exact ⟨x,y,u (i+1),r,s,t,(z.signal (i+1)).1⟩

theorem Cycle.ordered (z : Cycle lit f u v) (h : a≤b) : v a≤v b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b _ ih =>
    exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_trans (z.cross b) (z.inside (b+1))))

def Intact (g : Nat → Bool) (u v : Nat → Nat) (i : Nat) :=
  heard g (u i) ∧ heard g (v i)

theorem Cycle.detect (z : Cycle lit f u v) (p : Feed f g start spacing)
    (r : Intact g u v i) (s : Intact g u v (i+1)) (l : v (i+1)<n) :
    alarm lit g n=true := by
  have bound := (z.ends i).bound p
  exact (exact _ _ _).mpr ⟨_,l,⟨v i,Nat.lt_trans (z.cross i) (z.inside _),
    ⟨_,p.present (z.signal i) r.1 r.2⟩,bound⟩,⟨_,p.present (z.signal _) s.1 s.2⟩⟩


end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge.Sparse
