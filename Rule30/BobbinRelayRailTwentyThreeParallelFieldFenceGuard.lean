import Rule30.BobbinRelayRailTwentyThreeParallelFieldFenceLocal

/-!
The cost of a tile is 27 times its number of rays minus
40 times its elapsed ticks. Track this difference additively
along the existing finite proofs of the arithmetic transitions.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

variable {q q' : Int}

structure Guard (u v : Trace) (w : List Bool) (k : Nat) (q : Int) : Prop where
  works : Works u v w k
  quiet : ∀{x s : Tape} {n h : Nat}, 2≤n → Distance x n h → Mark (steps x (12*h)) n u →
    drop x n=prefixTape w s → Stable s → credit n h≤q → Quiet x n (width w)

theorem move (f : Works u v w k) (hn : 2≤n)
    (a : Distance x n h) (o : Mark (steps x (12*h)) n u)
    (d : drop x n=prefixTape w s) (e : Stable s) :
    Distance x (n+width w) (h+k) ∧ Mark (steps x (12*(h+k))) (n+width w) v := by
  have t := a.stock d (prepend _ e)
  obtain ⟨⟨y,_⟩,g⟩ := f hn o t e
  constructor
  · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*h),Profile.join,reverse_cancel,g,
      across a t,Nat.add_comm h k,append_train]
  · rw [Nat.mul_add,steps_add]
    exact y

theorem guard (f : Works u v [b] k) (p : good u b q=true) : Guard u v [b] k q := by
  refine ⟨f,?_⟩
  intro x s n h _ a o d e j
  rw [width,width,Nat.add_zero]
  exact single p a o d e j

theorem adjacent (a : Quiet x n i) (b : Quiet x (n+i) j) : Quiet x n (i+j) := by
  intro t r l h
  by_cases e : r<i
  · exact a t r e h
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (by omega : i≤r)
  rw [←Nat.add_assoc]
  exact b t s (by omega) (by omega)

theorem loadAppend (w p : List Bool) (s : Tape) :
    prefixTape (w++p) s=prefixTape w (prefixTape p s) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.cons_append,prefixTape,ih]

theorem along (w p : List Bool) : width (w++p)=width w+width p := by
  induction w with
  | nil => simp [width]
  | cons b w ih => simp [width,ih,Nat.add_assoc]

theorem Guard.follow (f : Guard u v w k q)
    (g : Guard v z p m (q+27*↑(width w)-480*↑k)) :
    Guard u z (w++p) (k+m) q := by
  refine ⟨Works.follow f.works g.works,?_⟩
  intro x s n h hn a o d e j
  rw [loadAppend] at d
  obtain ⟨l,i⟩ := move f.works hn a o d (prepend _ e)
  rw [along]
  exact adjacent (f.quiet hn a o d (prepend _ e) j)
    (g.quiet (by omega) l i (endStock d) e (by unfold credit at *;omega))

theorem Guard.allow (f : Guard u v w k q) (l : q'≤q) : Guard u v w k q' :=
  ⟨f.works,fun hn a o d e j => f.quiet hn a o d e (by omega)⟩

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
