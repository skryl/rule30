import Rule30.CouplerStripeSwitchRegisterRight
import Rule30.CouplerStripeSwitchArrivalAtlas

/-! Any memory word can be written literally before the senders
are positioned. Rays 305, 306 and 307 carry the active bits. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Arrival (Program sheet Leading representative)
open Carrier (Agree ray)

def idle (w : Nat) (m : Row) : Row := fun j =>
  if 305-↑w≤j ∧ j≤307 then m j else background j

def load (w : Nat) (m : Row) (a : Program) : Row := fun j =>
  if 308≤j then sheet a j else idle w m j

def time (n : Nat) := 490*n

structure Comes (a : Program) (n : Nat) (p : Bool × Bool) : Prop where
  nonzero : 1≤n
  lead : Leading a n (representative p) false

variable {w n : Nat} {m : Row} {a : Program} {p : Bool × Bool}

theorem loaded (a : Program) (m : Row) (w : Nat) (j : Int)
    (l : 305-↑w≤j) (h : j≤307) : load w m a j=m j := by
  rw [load,if_neg (by omega),idle,if_pos ⟨l,h⟩]

theorem eastern (a : Program) (m : Row) (w : Nat) :
    Shared 308 (load w m a) (sheet a) := by
  intro j l
  rw [load,if_pos l]

theorem untouched (m : Row) (w : Nat) : Shared 308 (idle w m) background := by
  intro j l
  rw [idle,if_neg (by omega)]

theorem idlePeriod (m : Row) (w : Nat) :
    Cycle (idle w m) (305-↑w) (490*2^(w+3)) := by
  have h := (periodic (untouched m w)).extend (w+3)
  rwa [show (308:Int)-↑(w+3:Nat)=305-↑w by omega] at h

theorem Comes.early (h : Comes a n p) (w : Nat) (m : Row) :
    Agree (2*↑(time n)+139) (load w m a) (idle w m) := by
  intro j l
  unfold load
  split
  · rw [h.lead.vacant j (by
      unfold Arrival.origin time at *
      rw [show Arrival.shift false=0 by decide]
      omega),idle,if_neg (by omega)]
  rfl

theorem Comes.wait (h : Comes a n p) (t : Nat) (j : Int)
    (u : j+2*↑t≤2*↑(time n)+139) :
    right (load w m a) t j=right (idle w m) t j := by
  rw [west,west]
  exact (h.early w m).after t _ u

theorem Comes.raw (h : Comes a n p) (t : Nat) (j k : Int)
    (l : 308≤j) (e : j+2*↑t=2*↑(time n)+k) (u : k≤388) :
    right (load w m a) t j=ray (Triple.field (representative p)) t k := by
  rw [(eastern a m w).after t _ l,west,e,
    show 2*↑(time n)=(↑(Arrival.origin n false):Int) by
      unfold Arrival.origin time
      rw [show Arrival.shift false=0 by decide]
      omega,h.lead.raw t k u,show Arrival.phase false=0 by decide,Nat.zero_add]

theorem Comes.settled (h : Comes a n p) (t : Nat) (j k : Int)
    (b : 294≤t) (l : 308≤j) (e : j+2*↑t=2*↑(time n)+k) (u : k≤388) :
    right (load w m a) t j=ray (Triple.field (representative p)) (294+t%14) k := by
  rw [h.raw t j k l e u]
  have z := ((Triple.cycle (representative p)).later (t:=294+t%14) (by omega)).times
    ((t-294)/14)
  unfold Clock.Returns at z
  rw [show 294+t%14+14*((t-294)/14)=t by omega] at z
  exact z k u

theorem Comes.bound (h : Comes a n p) : 490≤time n := by
  have e := h.nonzero
  unfold time
  omega

end Rule30.WriteChain.Switch.Register
