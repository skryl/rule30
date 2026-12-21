import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionStream

/-!
At every legal step the new arithmetic count and control live together
at the next boundary. The zero observation is on the fixed nominal
schedule. A nonzero count delays the live control by twelve ticks
per pulse, without changing the instruction order.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Motion
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic.Store

structure Cursor where
  count : Nat
  bit : Bool

def Cursor.next (r : Cursor) (o : Flow.Op) (b : Bool) : Cursor :=
  ⟨o.update r.count r.bit b,o.next (r.bit,b)⟩

def state (f : Code) (a : Tape) (r : Cursor) : Nat → Cursor
  | 0 => r
  | j+1 => (state f a r j).next (f j) (a j)

def Legal (f : Code) (a : Tape) (r : Cursor) (k : Nat) : Prop :=
  ∀j<k,(f j).allowed (state f a r j).count (state f a r j).bit (a j)

structure LiveAt (x : Tape) (n : Nat) (r : Cursor) (f : Code) (a : Tape) (j : Nat) : Prop where
  pulses : Distance x n r.count
  marker : Mark (steps x (12*r.count)) n (prolonged (!r.bit))
  data : drop x n=stream f a j

structure Contact (x : Tape) (n : Nat) (b : Bool) (f : Code) (a : Tape) (j : Nat) : Prop where
  live : Mark x n (prolonged (!b))
  data : drop x n=stream f a j

variable {x a : Tape} {f : Code} {n j k : Nat} {r : Cursor} {b : Bool}

theorem LiveAt.contact (h : LiveAt x n r f a j) :
    Contact (steps x (12*r.count)) n r.bit f a j := by
  refine ⟨h.marker,?_⟩
  rw [Repeat.before,show trace _ _ _=stack _ from h.pulses,h.data,unchanged]

theorem Contact.tap (h : Contact x n b f a j) : steps x 9 (n+10)=b :=
  Command.bit h.live (h.data.trans (latchAt _ _ _))

theorem LiveAt.enter (hn : 2≤n) (h : LiveAt x n r f a j) :
    Running (steps x 228) (n+338) r.count r.bit ∧ drop (steps x 228) (n+338)=action f a j := by
  obtain ⟨p,c,d⟩ := pass (beginStep r.bit) hn h.pulses h.marker
    (h.data.trans (split f a j)) (actionStable _ _ _)
  exact ⟨⟨p,c⟩,d⟩

theorem LiveAt.probe (hn : 2≤n) (h : LiveAt x n r f a j) :
    steps x 2499 (n+3548)=decide (r.count=0) := by
  obtain ⟨p,d⟩ := h.enter hn
  have e := (f j).zero (by omega) p (show drop _ _=(f j).raw (a j) (exitTape f a j) from d)
  rw [←steps_add,Nat.add_assoc n] at e
  exact e

theorem LiveAt.step (hn : 2≤n) (h : LiveAt x n r f a j)
    (l : (f j).allowed r.count r.bit (a j)) :
    LiveAt (steps x 4008) (n+5850) (r.next (f j) (a j)) f a (j+1) := by
  obtain ⟨p,d⟩ := h.enter hn
  obtain ⟨v,w⟩ := (f j).step (by omega) p (d.trans (prepared f a j)) l
  obtain ⟨g,y,z⟩ := pass (restore _) (by omega) v.pulses v.mark
    (show drop _ _=tape back (stream f a (j+1)) from w) (unchanged _ _ _)
  rw [show 4008=228+3636+144 by rfl,steps_add,steps_add,
    show n+5850=n+338+5308+204 by omega]
  exact ⟨g,y,z⟩

theorem LiveAt.run (hn : 2≤n) (h : LiveAt x n r f a 0) (l : Legal f a r k) :
    LiveAt (steps x (4008*k)) (n+5850*k) (state f a r k) f a k := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero,Nat.add_zero,state,steps] using h
  | succ k ih =>
    have e := ih (fun j v => l j (by omega))
    rw [Nat.mul_succ,Nat.mul_succ,steps_add,←Nat.add_assoc,state]
    exact e.step (by omega) (l k (by omega))

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
