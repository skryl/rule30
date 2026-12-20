import Rule30.HiddenFollowTallyOrbit
import Rule30.GridRevisitPhaseStore

/-!
A physical bank receives the signed total. The western preload
uses only the requested initial residue and the instruction count.
Both extreme tails are zero. At contact the entire western half
line has the phase for the accumulated balance, with a known bias.
-/
namespace Rule30.HiddenFollow.Phase.Tally.Meter
open HiddenTile
open Ruler (frame)
open Fir (view)
open Grid.Revisit.PhaseCounter (Value)
open Grid.Revisit.PhaseCounter.Bank (reference phase Holds leading)

def preload (a : Value) (n : Nat) := 34*(3-a.val+n)+17+90*n
def west (a : Value) (n : Nat) : Row := fun i => reference (preload a n) (i-ray n)

def row (a : Value) (b c e : Bool) (u : List Job) :=
  load (west a u.length) b c e u

def count (a : Value) (d : Bool) (u : List Job) : Nat :=
  ((155:Int)+276*↑u.length-↑a.val-total d u).toNat

theorem schedule (a : Value) (d : Bool) (u : List Job) :
    ↑(count a d u)+↑a.val+total d u=(155:Int)+276*↑u.length ∧
    preload a u.length+contact d u=34*count a d u := by
  have e := bound d u
  have g := (clock d u).2
  unfold count preload
  omega

theorem finite (a : Value) (b c e : Bool) (u : List Job) (i : Int)
    (l : i<ray u.length-2*↑(preload a u.length) ∨ 44≤i) :
    row a b c e u i=false := by
  rcases l with l|l
  · rw [row,Tally.west _ _ _ _ _ _ (by omega),west]
    exact (leading _).2 _ (by omega)
  exact Tally.east _ _ _ _ _ _ l

theorem during (a : Value) (b c e : Bool) (u : List Job) (t : Nat)
    (l : t≤contact (init b c e) u) :
    ∀ i<0, frame (row a b c e u) t (ray u.length+i)=reference (preload a u.length+t) i := by
  let j := ray u.length
  let x := row a b c e u
  have z := (delivered (west a u.length) b c e u).1
  have g : ∀ r<t, Border (frame (view x j) r) 0 (35+90*u.length+r) := by
    intro r q
    obtain ⟨m,s,d⟩ := z r (by omega)
    rw [Tap.plane]
    refine ⟨m,fun k h => ?_,d⟩
    rw [view,Int.zero_add]
    exact s k h
  intro i w
  have r : Holds (view x j) i (preload a u.length) := by
    intro k _ y
    rw [view]
    change load (west a u.length) b c e u (ray u.length+k)=_
    rw [Tally.west _ _ _ _ _ _ (by omega),west,show ray u.length+k-ray u.length=k by omega]
  have v := r.progress (by unfold preload;omega) g
  rw [Tap.plane] at v
  exact v i (by omega) w

theorem arrived (a : Value) (b c e : Bool) (u : List Job) :
    let x := row a b c e u
    let d := init b c e
    let t := contact d u
    State.low.On (frame x t) (ray u.length) ∧
    ∀ i<0, frame x t (ray u.length+i)=phase (count a d u) i := by
  refine ⟨(delivered (west a u.length) b c e u).2.1,?_⟩
  have z := during a b c e u _ (Nat.le_refl _)
  rw [(schedule a (init b c e) u).2] at z
  exact z

theorem distinct (a : Value) (b c e : Bool) (u v : List Job)
    (w : u.length=v.length) (l : total (init b c e) u<total (init b c e) v) :
    ∃ i<0, let d := init b c e
      frame (row a b c e u) (contact d u) (ray u.length+i)≠
      frame (row a b c e v) (contact d v) (ray v.length+i) := by
  let d := init b c e
  have f : count a d v<count a d u := by
    have g := (schedule a d u).1
    have z := (schedule a d v).1
    change total d u<total d v at l
    omega
  let i : Int := -2*↑(34*count a d u:Nat)
  have z : i<0 := by unfold i;omega
  refine ⟨i,z,?_⟩
  dsimp only
  rw [(arrived a b c e u).2 i z,(arrived a b c e v).2 i z,phase,phase,
    (leading (34*count a d u)).1,(leading (34*count a d v)).2 i (by unfold i;omega)]
  decide

end Rule30.HiddenFollow.Phase.Tally.Meter
