import Rule30.BobbinRelayRailTwinStageRaceGuardStock
import Rule30.BobbinRelayRailTwinStageRaceLockRun
import Rule30.Simulation

/-!
A rolling front of the MINUS carrier. Each 713-ray interval eventually
emits a low at its eastern edge. Until that arrival the whole interval
has its exact idle phase. Arrival time includes an unbounded incoming
count and depends on a live bit carried by the pulse.
-/
namespace Rule30.Grid.Revisit.ClockRail
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

def slab (t : Nat) := Repeat.manyBits (part pulse t) minusBits
def speed (b : Bool) := if b then 510 else 495
def date (i : Nat) (b : Bool) (k : Nat) := 15*i+speed b*k
def pulseAt (i : Nat) (b : Bool) (k : Nat) := i+gain false b*k
def Post (x : Tape) (n i : Nat) (b : Bool) :=
  2≤n ∧ Primed x n pulse (15*i) (Turn.lead b) ∧ drop x n=Race.tail

variable {x : Tape} {n i t k : Nat} {b : Bool}

theorem show_date (i : Nat) (b : Bool) (k : Nat) : date i b k=15*pulseAt i b k := by
  cases b <;> simp [date,pulseAt,speed,gain] <;> omega

theorem Post.later (h : Post x n i b) (k : Nat) :
    Post x (n+713*k) (pulseAt i b k) b := by
  induction k with
  | zero => simpa only [pulseAt,Nat.mul_zero,Nat.add_zero]
  | succ k ih =>
    have p := one ih.1 ih.2.1 (ih.2.2.trans Plain.next)
    rw [Nat.mul_succ,←Nat.add_assoc,show pulseAt i b (k+1)=pulseAt i b k+gain false b by
      unfold pulseAt;rw [Nat.mul_succ,←Nat.add_assoc]]
    exact ⟨by omega,p⟩

theorem Post.early (h : Post x n i b) (l : t≤15*i) :
    trace (steps x t) n t=Twin.past pulse t := by
  by_cases a : t%15=0
  · have e := Renew.prefixTrain (r:=t/15) (AndWave.exactFront h.2.1) (by omega)
    rw [show 15*(t/15)=t by omega] at e
    rw [e,Twin.past,part,a]
    rfl
  let d := 15-t%15
  have e := Renew.prefixTrain (r:=t/15+1) (AndWave.exactFront h.2.1) (by omega)
  rw [show 15*(t/15+1)=t+d by unfold d;omega,steps_add,Nat.add_comm t d,
    Profile.join,reverse_cancel,Twin.train] at e
  have g := congrArg (List.drop d) e
  rw [List.drop_left' (Counter.size _ _ _), List.drop_append_of_le_length
    (by change d≤15;unfold d;omega)] at g
  exact g

theorem Post.word (h : Post x n i b) (l : t≤date i b k) :
    Window (steps x t) (n+713*k) 713 (slab t).testBit := by
  have a := h.later k
  rw [show_date] at l
  exact Guard.Stable.base.window (Stage.unpack (a.2.2.trans Plain.next)).1 (a.early l)

theorem Post.low (h : Post x n i b) (k : Nat) :
    steps x (date i b k) (n+713*k-1)=false := by
  have p := (h.later k)
  have q := AndWave.exactFront p.2.1
  rw [show n+713*k=n+713*k-1+1 by have := p.1;omega] at q
  rw [show_date]
  exact forward_end q

end Rule30.Grid.Revisit.ClockRail
