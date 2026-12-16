import Rule30.DoubleRelayBobbinTrackPostBreakAlarm
import Rule30.DoubleRelayBobbinTrackPostBeamPulse

/-! External retiming to one clearing pin. The clock does not test
the selected raw bit, but its parity already contains the answer.
Both the original appointment and the quotient are external. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Breach
open Penta.Observer (headDate bit)
open Penta.Path (slot quantum)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable (c p : CTS.Program) (w : Word) (select : Nat → Bool)

def delay (q t : Nat) := 440*(t*t)+220*((t-1)/q+1)

def call (i : Nat) := delay (quantum c w i) (headDate c p w i)

def requests : Requests := fun t =>
  (List.range (t+1)).any fun i => decide (select i=true ∧ call c p w i=t)

theorem timing (i : Nat) :
    call c p w i=440*(headDate c p w i*headDate c p w i)+220*(slot p w i+1) := by
  have g := Beam.minimum c w i
  rw [call,delay,Penta.Path.emission,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]

theorem waits (i : Nat) : headDate c p w i<call c p w i := by
  have h : 0<headDate c p w i := by rw [Penta.Path.emission];omega
  have u := Nat.le_mul_of_pos_left (headDate c p w i) h
  rw [timing]
  omega

theorem order {i j : Nat} (l : i<j) : call c p w i<call c p w j := by
  have a : headDate c p w i<headDate c p w j := by
    induction j with
    | zero => omega
    | succ k ih =>
      have p' := (Penta.Observer.order c p w k).2
      have q' := (Penta.Observer.order c p w (k+1)).1
      rcases Nat.eq_or_lt_of_le (by omega : i≤k) with rfl|u
      · omega
      have := ih u
      omega
  have u := Nat.mul_le_mul a a
  rw [Nat.succ_mul,Nat.mul_succ] at u
  have e : slot p w i≤headDate c p w i := by
    rw [Penta.Path.emission]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by have := Beam.minimum c w i;omega))
      (Nat.le_succ _)
  rw [timing,timing];omega

theorem booked (t : Nat) : requests c p w select t=true ↔
    ∃i,select i=true ∧ call c p w i=t := by
  simp only [requests,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,_,u⟩;exact ⟨i,u⟩
  rintro ⟨i,b,rfl⟩
  have := Beam.lower c p w i
  have := waits c p w i
  exact ⟨i,by omega,b,rfl⟩

theorem phases (i : Nat) :
    call c p w i%220=0 ∧ (call c p w i%440=0 ↔ bit c p w i=true) := by
  rw [timing,Penta.Path.raw,decide_eq_true_eq]
  omega

theorem hit : Hit (requests c p w select) ↔ ∃i,select i=true ∧ bit c p w i=true := by
  constructor
  · rintro ⟨j,u⟩
    obtain ⟨i,e,a⟩ := (booked c p w select _).mp u
    exact ⟨i,e,(phases c p w i).2.mp (by omega)⟩
  rintro ⟨i,e,a⟩
  have := (phases c p w i).2.mpr a
  exact ⟨call c p w i/440,(booked c p w select _).mpr ⟨i,e,by omega⟩⟩

open Penta.Pulse (source input)

def receiver (p : Two.CM.Table) (s : Two.CM.State) (service : Nat → Bool) :=
  station 0 (requests c source (input p s) (Beam.eligible service))

theorem pulse (p : Two.CM.Table) (s : Two.CM.State) {service : Nat → Bool}
    (l : Beam.live service) :
    ((∃t,(mark (-60)).fires (receiver c p s service t)) ↔ Two.CM.Terminates p s) ∧
    (frequent (fun t => gap (receiver c p s service t) (-60)) ↔ Two.CM.Terminates p s) := by
  have g := (hit c source (input p s) (Beam.eligible service)).trans (Beam.has_high c p s service l)
  exact ⟨(literal 0 _ 20).trans g,(persistent (m:=0) (i:= -60) (by decide) _).trans g⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Breach
