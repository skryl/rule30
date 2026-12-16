import Rule30.DoubleRelayBobbinTrackMirrorDisjoint

/-! The nine-sample terminal signal repeats infinitely often at spurious times in a genuine nonhalting counter execution. Each copied date has the correct residue. Every raw moving row of the positive trajectory occurs in the same translated copy. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Mirror
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

local notation "P" => Latch.Script.program
local notation "L" => List.length (Queue.data P)

/-- This test checks the ordinal residue and all nine physical cells.
It omits *only* the opening predicate. -/
def nine (x : Row) (n t : Nat) := n%8=0 ∧
  Retry.inspect x (Contact.tests L x n t (Weave.input [false]))=true

def report (x y : Nat) := Contact.sensor L (board x y)

variable {k M a b D : Nat}

theorem genuine {a b n t : Nat} :
    report a b n t ↔ nine (board a b) n t ∧ opening a b n t := by
  exact ⟨fun r => ⟨⟨r.1,r.2.2⟩,r.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

theorem accepts (a b : Nat) :
    (∃j,∀i,∃t,report a b (j+40*i) t) ↔ a≤b := by
  constructor
  · rintro ⟨j,h⟩
    exact (faithful ..).mp ⟨_,h 0⟩
  intro l
  obtain ⟨j,h⟩ := (Latch.Script.recurring program (start a b)).mpr ((decides a b).mpr l)
  exact ⟨j,fun i => (h _).mpr (Nat.mul_mod_right ..)⟩

variable (e : Twin k M a b D)
include e

theorem Twin.inspect (n t : Nat) (u : Word) :
    Retry.inspect (board b a) (Contact.tests L (board b a) n (D+t) u)=
      Retry.inspect (board a b) (Contact.tests L (board a b) n t u) := by
  rw [Contact.tests,Contact.tests,Retry.later,Retry.later,(e.same t).2]
  rw [show Queue.board L (board b a)=Queue.panel P from
        (Queue.fixedClock (Queue.ready P (tape b a))).1,
    show Queue.board L (board a b)=Queue.panel P from
        (Queue.fixedClock (Queue.ready P (tape a b))).1]

theorem Twin.transfer {n t : Nat} (r : report a b n t) :
    nine (board b a) n (D+t) ∧ ∀m,¬opening b a m (D+t) := by
  obtain ⟨⟨g,p⟩,o⟩ := genuine.mp r
  exact ⟨⟨g,(e.inspect ..).trans p⟩,e.missing o⟩

theorem Twin.false_train :
    (∀n t,¬report b a n t) ∧
    ∃j,∀i,∃t,j+40*i≤t ∧ report a b (j+40*i) t ∧
      (D+t)%M=t%M ∧ nine (board b a) (j+40*i) (D+t) ∧
      (∀m,¬opening b a m (D+t)) ∧
      (∀s,Ruler.frame (board b a) (D+s)=Ruler.frame (board a b) s) := by
  constructor
  · exact fun n t h => Nat.not_le_of_gt e.ordered ((faithful b a).mp ⟨n,t,h⟩)
  obtain ⟨j,h⟩ := (accepts a b).mpr (Nat.le_of_lt e.ordered)
  refine ⟨j,fun i => ?_⟩
  obtain ⟨t,r⟩ := h i
  have d := e.transfer r
  have m : Contact.Open (P).size L ((Queue.code P).row (tape a b)) (j+40*i) t :=
    (genuine.mp r).2
  exact ⟨t,m.long,r,(e.same t).1,d.1,d.2,fun s => (e.same s).2⟩

end Rule30.DoubleRelay.Bobbin.Track.Mirror
