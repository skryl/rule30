import Rule30.TrackSpoolQuotientDelayPaceChargeRollGate

/-!
The second timestamp has a local definition. It is the first
departure from the known pair clock with a low cell immediately to
the west. The same criterion works on the original run and after a
single live edit of the second control.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
open HiddenFollow.Phase (eff)
open LampStop.Octave.Half (parity)
open LampStop.Octave.Half.Band (Pair)
open Order (Word binary)
open Queue (baseTime outTime)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxHeartbeats 3000000

def Mark (y : Row) (j : Int) (n r : Nat) :=
  ¬Pair (drive (baseTime (n+1))) y (port j) r ∧ y (port j-1)=false

def First (f : Nat → Row) (j : Int) (n r : Nat) :=
  Mark (f r) j n r ∧ ∀i,i<r → ¬Mark (f i) j n i

def resume (y z : Row) (t r : Nat) :=
  if r<t then frame y r else frame z (r-t)

def endTime (b d g : Bool) (w : Word) := outTime b (d::w)+pause g

variable {y z : Row} {j : Int} {n i r : Nat} {b d e g : Bool} {w : Word}

theorem First.unique {f : Nat → Row} (a : First f j n r) (b : First f j n i) :
    r=i := by
  have h : ¬i<r := fun l => a.2 i l b.1
  have k : ¬r<i := fun l => b.2 r l a.1
  omega

theorem starts (h : Gate z (port j) g e) :
    Mark (frame z (pause g)) j w.length (endTime b d g w) := by
  refine ⟨?_,h.2.2.1⟩
  intro r
  obtain ⟨a,u,f⟩ := r.small
  have l := u 0 (by decide)
  have k := u 1 (by decide)
  simp only [Int.add_zero,Int.natCast_zero,Int.natCast_one] at l k
  rw [h.2.2.2.1] at l
  rw [h.2.2.2.2.1] at k
  rw [endTime,outTime,←lag,Nat.add_assoc,List.length_cons,aligned] at f
  exact (by decide : ∀v : Fin 4,∀B G : Bool,
    (!G)=v.val.testBit 0 → G=v.val.testBit 1 →
      eff v.val≠edge (wait B+pause G)) a b g l k f

theorem runGate (h : Queue.First y j (d::w).length (outTime b (d::w)))
    (a : Gate z (port j) g e) :
    First (resume y z (outTime b (d::w))) j w.length (endTime b d g w) := by
  constructor
  · rw [resume,if_neg (by unfold endTime;omega),
      show endTime b d g w-outTime b (d::w)=pause g by unfold endTime;omega]
    exact starts a
  intro r l m
  by_cases k : r<outTime b (d::w)
  · rw [resume,if_pos k] at m
    exact m.1 (h.1 r k)
  rw [resume,if_neg k] at m
  have u := a.2.1 (r-outTime b (d::w)) (by unfold endTime at l;omega)
  exact Bool.false_ne_true (m.2.symm.trans u)

theorem same (x : Row) (t : Nat) : resume x (frame x t) t=frame x := by
  funext k
  rw [resume]
  split
  · rfl
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)]

theorem first (x : Row) (j : Int) (b d : Bool) (w : Word) :
    First (frame (load x j b (d::w))) j w.length (endTime b d d w) := by
  have f := (Queue.contact (reserve x j (d::w).length) j b (d::w)).2.1
  have h := runGate f (normal (contact x j b d w))
  change First (resume (load x j b (d::w)) (frame (load x j b (d::w)) (outTime b (d::w)))
    (outTime b (d::w))) j _ _ at h
  rwa [same] at h

theorem trial (x : Row) (j : Int) (b d : Bool) (w : Word) (g : Bool) :
    let y := load x j b (d::w)
    let t := outTime b (d::w)
    let z := put (frame y t) (port j-1) (!g)
    First (resume y z t) j w.length (endTime b d g w) ∧
    Gate z (port j) g (parity (binary w)) := by
  have f := (Queue.contact (reserve x j (d::w).length) j b (d::w)).2.1
  have a := write (contact x j b d w) g
  exact ⟨runGate f a,a⟩

end Rule30.TrackSpool.Quotient.Delay.Pace.Charge.Roll
