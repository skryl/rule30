import Rule30.BobbinParityPhase

/-! The physical rank-fifteen gate operates on a pending source high and its output can trip the stationary alarm. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Parity
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open RawCounter (parity mixed)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {a b : Bool} {u v w : Word} {i j k m n p q r s t : Nat}

def board (n : Nat) := Contact.clock n true true
def time (q m : Nat) := Contact.write+q+256*m
def raw (n t : Nat) := Contact.real n true true t (Contact.bit n t)
def sensed (n t : Nat) :=
  Contact.real n true true t (Contact.bit n t+1) ||
    Contact.real n true true t (Contact.bit n t+2)

theorem literal (n t : Nat) (j : Int) :
    frame (board n).x t ((board n).tap 15+j)=
      Contact.real n true true t (Contact.bit n t+j) := by
  have h := Contact.physical n true true t
  rw [board,Contact.tapped,show (Contact.clock n true true).x=Contact.patch n true true by rfl,
    ←h,Contact.view,Crossing.view,←Contact.coordinate]
  congr 1
  unfold Crossing.point
  omega

theorem cell (n q m : Nat) :
    digit (board n) (Contact.write+q) m 15=raw n (time q m) := by
  have h := literal n (time q m) 0
  rw [Int.add_zero,Int.add_zero] at h
  exact h

theorem readout (n q m : Nat) :
    control (board n) (Contact.write+q) m 15=sensed n (time q m) :=
  by rw [control,state,literal,literal];rfl

theorem deadline (q m : Nat) (l : q<256) (r : m<2^15) :
    Contact.write≤time q m ∧ time q m+1≤Contact.read := by
  unfold time Contact.write Contact.read
  omega

theorem prior (n q m : Nat) (l : q<256) (r : m<2^16) :
    Contact.write≤time q m ∧ time q m+1≤Contact.arrival n := by
  rw [(Contact.timing _).2.1]
  unfold time Contact.write
  omega

theorem status (n t : Nat) :
    raw n (t+1)=(raw n t ^^ sensed n t) := by
  unfold raw sensed Contact.real
  rw [run,Rule30.step,show Contact.bit n (t+1)=Contact.bit n t+1 by unfold Contact.bit;omega,
    Int.add_sub_cancel,show Contact.bit n t+1+1=Contact.bit n t+2 by omega]
  rfl

def effective (n t : Nat) :=
  (∀ i w,¬Contact.parse n true true 14 (Contact.trial n t Contact.read) i (true::w)) ∧
    Crossing.reports (Contact.trial n t) (Contact.arrival n)

theorem directed (n t : Nat) (l : t≤Contact.read) : effective n t := by
  obtain ⟨_,h,_,v⟩ := Contact.causal n l
  exact ⟨h,v⟩

theorem influential (n t : Nat) (l : t≤Contact.arrival n) :
    Crossing.reports (Contact.trial n t) (Contact.arrival n) := by
  have v : Contact.trial n t=Echo.trial (Contact.delay n) 21 t := by
    funext k
    rw [Contact.trial,Contact.splice,Contact.flip,Contact.real,Contact.reference,
      Echo.trial,QueueVeto.Frontier.Trace.edit,Echo.site,Contact.coordinate]
  rw [v]
  exact Echo.first _ (by unfold Echo.openPhase;decide) l

end Rule30.ForwardLoom.Bobbin.Fifo.Parity
