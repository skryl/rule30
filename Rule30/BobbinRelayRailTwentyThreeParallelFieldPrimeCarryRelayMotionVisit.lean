import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionRun

/-!
Follow the physical marker itself. Even when the prescribed signed
sum goes below zero, the marker travels forward. Its elapsed time
equals the nominal schedule plus twelve times the signed sum. A
companion experiment can invert one control cell at a live visit.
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

variable {x a : Tape} {f : Code} {n j k : Nat} {b : Bool}

def charge (f : Code) (a : Tape) (j : Nat) (b : Bool) := ((f j).charge (b,a j)).val
def next (f : Code) (a : Tape) (j : Nat) (b : Bool) := (f j).next (b,a j)
def lag (f : Code) (a : Tape) (j : Nat) (b : Bool) := 219+(144+12*(302+charge f a j b))

def control (f : Code) (a : Tape) (j : Nat) (b : Bool) : Nat → Bool
  | 0 => b
  | k+1 => next f a (j+k) (control f a j b k)

def travel (f : Code) (a : Tape) (j : Nat) (b : Bool) : Nat → Nat
  | 0 => 0
  | k+1 => travel f a j b k+(9+lag f a (j+k) (control f a j b k))

def balance (f : Code) (a : Tape) (j : Nat) (b : Bool) : Nat → Int
  | 0 => 0
  | k+1 => balance f a j b k+↑(charge f a (j+k) (control f a j b k))-1

theorem timing (f : Code) (a : Tape) (j : Nat) (b : Bool) (k : Nat) :
    (travel f a j b k : Int)=4008*↑k+12*balance f a j b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [travel,balance,lag];omega

theorem progress (f : Code) (a : Tape) (j : Nat) (b : Bool) (k : Nat) :
    3996*k≤travel f a j b k ∧ travel f a j b k≤4020*k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    have l : charge f a (j+k) (control f a j b k)<3 := Fin.isLt _
    rw [travel,lag]
    omega

private theorem raised {u : Bool} (hn : 2≤n) (h : Mark x n (pattern (label u)))
    (d : drop x n=tape forward (action f a j)) :
    Running (steps x 60) (n+98) 0 u ∧ drop (steps x 60) (n+98)=action f a j := by
  have e : Distance x n 0 := rfl
  obtain ⟨r,q,t⟩ := pass (put u) hn e h d (actionStable f a j)
  exact ⟨⟨r,q⟩,t⟩

theorem Contact.opened (hn : 2≤n) (h : Contact x n b f a j) (u : Bool) :
    Running (steps (paused x n u) 219) (n+338) 0 u ∧
      drop (steps (paused x n u) 219) (n+338)=action f a j := by
  obtain ⟨g,d⟩ := Command.relay hn h.live (h.data.trans (latchAt _ _ _)) u
  rw [Weight.waiting,actionStable] at d
  have k := raised (by omega) g d
  rw [←steps_add,show n+240+98=n+338 by omega] at k
  exact k

theorem Contact.force (hn : 2≤n) (h : Contact x n b f a j) (u : Bool) :
    Contact (steps (paused x n u) (lag f a j u)) (n+5850) (next f a j u) f a (j+1) := by
  obtain ⟨p,d⟩ := h.opened hn u
  obtain ⟨v,w⟩ := (f j).issue (by omega) p
    (show drop _ _=(f j).raw (a j) (exitTape f a j) from d)
  rw [Nat.zero_add] at v
  obtain ⟨g,y,z⟩ := pass (restore _) (by omega) v.pulses v.mark
    (show drop _ _=tape back (stream f a (j+1)) from w) (unchanged _ _ _)
  have e : LiveAt (steps (steps (paused x n u) 219) 144)
      (n+338+5308+204) ⟨302+charge f a j u,next f a j u⟩ f a (j+1) := ⟨g,y,z⟩
  rw [lag,steps_add,steps_add,show n+5850=n+338+5308+204 by omega]
  exact e.contact

theorem Contact.advance (hn : 2≤n) (h : Contact x n b f a j) :
    Contact (steps x (9+lag f a j b)) (n+5850) (next f a j b) f a (j+1) := by
  have e := h.force hn b
  rw [Command.same h.live (h.data.trans (latchAt _ _ _)),←steps_add] at e
  exact e

theorem Contact.run (hn : 2≤n) (h : Contact x n b f a j) (k : Nat) :
    Contact (steps x (travel f a j b k)) (n+5850*k) (control f a j b k) f a (j+k) := by
  induction k with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,travel,control,steps] using h
  | succ k ih =>
    rw [travel,control,steps_add,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.advance (by omega)

end Field.Pair.Prime.SixPulse.Command.Motion
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
