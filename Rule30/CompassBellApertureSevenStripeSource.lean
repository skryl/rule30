import Rule30.CompassBellApertureSevenRelay

/-!
A second fixed cyclic program, with periodic replenishment. Starting
from a finite replacement of the right-hand ether, it reproduces all
positive cells up to the first physical report, or continues forever.
-/
namespace Rule30.Watched.Control.Seven.Edge
open Scan

def base (w : List Bool) : Line := fun i => binary (Edge.seed w (1+↑i)) (decide (i=0))

def frame (w : List Bool) (d : Nat) (s : Line) :=
  board (scale w d) (extent w d) (phase d) s

def tape (w : List Bool) := reader.encode (frame w 0 (base w))
def target := reader.target
def start (w : List Bool) := CTS.initial reader.program (tape w)
def requested (w : List Bool) (d : Nat) := permit d (run (Edge.seed w) d)

theorem quiet (w : List Bool) (d : Nat) (q : ∀ i<d,requested w i=false) :
    Live d (run (Edge.seed w) d) := survives (leading w) d q

theorem track (w : List Bool) (d : Nat) (q : ∀ i<d,requested w i=false) :
    ∃ n s, d≤n ∧ reader.Clear (start w) n (reader.state 0 (frame w d s)) ∧
      MatchLine d (run (Edge.seed w) d) s := by
  induction d with
  | zero =>
    refine ⟨0,base w,Nat.le_refl _,?_,?_,?_⟩
    · rw [start,tape,←reader.initial];exact .nil _
    · intro i;rw [Nat.zero_add,base,(Scan.read _ _).1];rfl
    intro i;exact (Scan.read _ _).2
  | succ d ih =>
    have z : ∀ i<d,requested w i=false := fun i l => q i (by omega)
    obtain ⟨n,s,l,a,h⟩ := ih z
    have g := h.shift (quiet _ _ z)
    have b (i : Nat) (_ : i<extent w d) : probe model (phase d) s i=false := by
      apply Bool.eq_false_iff.mpr
      intro e
      exact Bool.false_ne_true ((q d (by omega)).symm.trans ((h.test _).mp e).2)
    obtain ⟨u,v,f⟩ := refreshBy model (enough w d) b (MatchLine.tail (d:=d) (w:=w) g)
    refine ⟨n+u,_,by omega,?_,g⟩
    rw [frame,later,grows]
    exact a.add f

theorem accepted {w : List Bool} {d : Nat} (q : ∀ i<d,requested w i=false)
    (h : requested w d=true) :
    First (stripe.row w) (d+1) ∧ Halts CTS.next target.marked (start w) := by
  obtain ⟨n,s,l,a,g⟩ := track w d q
  refine ⟨by rw [encoded];exact first (leading w) q h,a.push ?_⟩
  exact foundBy model (enough w d) (i:=d+1) (by unfold extent;omega)
    ((g.test _).mpr ⟨rfl,h⟩)

private theorem failed {p : Nat → Prop} (h : ¬∀ i,p i) : ∃ i,¬p i := by
  apply Classical.byContradiction
  intro z
  exact h (fun i => Classical.byContradiction (fun e => z ⟨i,e⟩))

theorem allOrFirst (w : List Bool) :
    (∀ i,requested w i=false) ∨ ∃ d,(∀ i<d,requested w i=false) ∧ requested w d=true := by
  by_cases h : ∀ i,requested w i=false
  · exact .inl h
  right
  obtain ⟨n,h⟩ := failed h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases p : ∀ i<n,requested w i=false
    · exact ⟨n,p,by cases e : requested w n;exact False.elim (h e);rfl⟩
    obtain ⟨i,b⟩ := failed p
    exact ih _ (Classical.byContradiction fun l => b (fun u => False.elim (l u)))
      (fun e => b (fun _ => e))

theorem alarm_iff (w : List Bool) :
    alarm.eventually (stripe.row w) ↔
      Halts CTS.next target.marked (CTS.initial target.prog (tape w)) := by
  rcases allOrFirst w with h|⟨d,q,l⟩
  · rw [encoded]
    constructor
    · rintro ⟨i,a⟩
      exact False.elim ((quiet w i (fun j _ => h j)).quiet a)
    rintro ⟨i,a⟩
    obtain ⟨n,s,b,g,z⟩ := track w (i+1) (fun j _ => h j)
    exact False.elim (g.avoid (by omega : i<n) a)
  obtain ⟨a,b⟩ := accepted q l
  exact iff_of_true ⟨_,a.1⟩ b

end Rule30.Watched.Control.Seven.Edge
