import Rule30.TwoSixValveTrackScan

/-!
The discovery transcript stores addresses and one word. No
table of periods enters discovery. Read the newest reference
from the already observed samples while the other probe moves.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)

def add (s : Board) (u : Line) (t : Nat) (j : Int) (n : Nat) : Line :=
  let b := u.now+t+(u.prev-j).toNat
  ⟨u.width+1,fun k => if k=u.width then j else u.sites k,
    prior (Pipe.live s j) b n,b⟩

def Grow (s : Board) (u v : Line) :=
  ∃ t j n, Search s u (u.prev-1) 0 t j n ∧ v=add s u t j n

inductive Found (s : Board) : Nat → Line → Prop where
  | empty : Found s 0 start
  | more {n : Nat} {u v : Line} : Found s n u → Grow s u v → Found s (n+1) v

variable {s : Board} {u v w : Line} {i j n : Nat}

theorem Grow.unique (e : Grow s u v) (f : Grow s u w) : v=w := by
  obtain ⟨_,_,_,x,rfl⟩ := e
  obtain ⟨_,_,_,y,rfl⟩ := f
  obtain ⟨rfl,rfl,rfl⟩ := x.unique y
  rfl

theorem Sound.more (h : Sound s u) (e : Grow s u v) :
    Sound s v ∧ v.width=u.width+1 ∧ v.now=u.now+2^u.width*gap s u+gap s u := by
  obtain ⟨_,_,_,x,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl⟩ := x.unique h.find
  have b := h.begin
  have l := Nat.le_mul_of_pos_right (2^u.width) (show 0<gap s u by unfold gap;omega)
  refine ⟨⟨h.good,?_,.inr ⟨u.width,rfl,?_,?_⟩⟩,rfl,rfl⟩
  · intro k d
    simp only [add] at d ⊢
    by_cases p : k=u.width
    · rw [if_pos p,p]
    rw [if_neg p,h.sites k (by omega)]
  · simp only [add];omega
  simp only [add,Line.prev,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,if_true]

theorem Found.sound (h : Calibrated s) (f : Found s n u) : Sound s u ∧ u.width=n := by
  induction f with
  | empty => exact ⟨initial h,rfl⟩
  | more _ e ih =>
    have t := ih.1.more e
    exact ⟨t.1,by rw [t.2.1,ih.2]⟩

theorem Found.unique (f : Found s n u) (g : Found s n v) : u=v := by
  induction f generalizing v with
  | empty => cases g;rfl
  | more _ t ih =>
    cases g with
    | more e z =>
      rw [←ih e] at z
      exact t.unique z

theorem exists_line (h : Calibrated s) (n : Nat) : ∃ u, Found s n u := by
  induction n with
  | zero => exact ⟨_,.empty⟩
  | succ n ih =>
    obtain ⟨u,g⟩ := ih
    exact ⟨_,g.more ⟨_,_,_,(g.sound h).1.find,rfl⟩⟩

theorem Found.taps (h : Calibrated s) (f : Found s n u) (l : j<n) :
    u.sites j=s.tap j := by
  obtain ⟨e,rfl⟩ := f.sound h
  exact e.sites _ l

theorem Found.original (h : Calibrated s) (f : Found s n u) :
    ∃ z, Scout.Found s n z ∧ z.sites=u.sites ∧ z.now≤u.now := by
  induction f with
  | empty => exact ⟨_,.empty,rfl,Nat.le_refl _⟩
  | @more n u v a b ih =>
    obtain ⟨z,e,r,w⟩ := ih
    obtain ⟨p,d⟩ := e.sound h
    obtain ⟨q,l⟩ := a.sound h
    have c : Scout.gap s z=gap s u := by
      rw [Scout.gap,gap,Scout.Line.prev,Line.prev,r,d,l]
    have y := q.begin
    have t : 1≤gap s u := by unfold gap;omega
    obtain ⟨_,_,g⟩ := q.more b
    obtain ⟨_,_,_,x,rfl⟩ := b
    obtain ⟨rfl,rfl,rfl⟩ := x.unique q.find
    refine ⟨_,e.more ⟨_,_,p.find,rfl⟩,?_,?_⟩
    · simp only [Scout.add,add,d,l,r]
    simp only [Scout.add,d,c]
    rw [l] at g ⊢
    omega

end Rule30.Two.Six.Valve.Track
