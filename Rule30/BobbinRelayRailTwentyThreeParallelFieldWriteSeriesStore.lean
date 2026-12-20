import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteSeries

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every pending input may be changed independently at any of
its clock visits. The resulting full row is exactly the one
from installing the new program at time zero. This includes
the simultaneous initial contact time of all instructions.
-/

namespace Field.Write.Series
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

def index (a : Bits) (c : Bool) (j : Nat) := 8*j+count a c j
def edit (a : Bits) (j : Nat) (b : Bool) : Bits := fun r => if r=j then b else a r
def date (r : Nat) := 12*r+8

variable (a : Bits) (c : Bool)

theorem carried (j : Nat) : Running (board a c) (port j) (index a c j) c := by
  induction j with
  | zero => exact (boot _ _).1
  | succ j ih =>
    have t := ih.pulses.stock (literal a c j) (ready _ (stable a (j+1)))
    have r := entry (by unfold port;omega) ih.mark t
    have v := across ih.pulses t
    rw [show port (j+1)=port j+152 by unfold port;omega,
      show index a c (j+1)=index a c j+(8+(plus (a j) c).toNat) by unfold index;rw [count];omega]
    refine ⟨?_,?_⟩
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*(index a c j)),Profile.join,
        reverse_cancel,show trace _ _ _=_ from r.pulses,show trace _ _ _=_ from v,
        Nat.add_comm (index a c j),←append_train]
    · rw [Nat.mul_add,steps_add]
      exact r.mark

theorem pending (l : k≤index a c j) :
    Running (steps (board a c) (12*k)) (port j) (index a c j-k) c ∧
    drop (steps (board a c) (12*k)) (port j)=slot (a j) (rules a (j+1)) := by
  have h := carried a c j
  rw [show index a c j=k+(index a c j-k) by omega] at h
  exact ⟨h.delay,h.pulses.split.1.stock (literal a c j) (ready _ (stable a (j+1)))⟩

theorem data (l : k≤index a c j) :
    steps (board a c) (date k) (port j+17)=(!a j) := by
  obtain ⟨v,d⟩ := pending a c l
  rw [date,steps_add]
  exact pin (s:=prefixTape suffix (rules a (j+1))) v d

theorem same (j : Nat) (b : Bool) : ∀r<port j,board a c r=board (edit a j b) c r := by
  intro r l
  unfold port at l
  rw [board,board,Rec.concat,Rec.concat]
  split
  · rfl
  rw [rules,rules,edit,if_neg (by omega)]

theorem later (j : Nat) (b : Bool) : rules (edit a j b) (j+1)=rules a (j+1) := by
  funext r
  rw [rules,rules,edit,if_neg (by omega)]

theorem rewrite (l : k≤index a c j) (b : Bool) :
    steps (board (edit a j b) c) (date k)=
    RingScan.replace (steps (board a c) (date k)) (port j+17) (!b) := by
  obtain ⟨v,d⟩ := pending a c l
  have e := same a c j b
  have g := Machine.Fixed.localState (by unfold port;omega) (carried a c j) e
  rw [show index a c j=k+(index a c j-k) by omega] at g
  have f := g.pulses.split.1.stock (literal (edit a j b) c j)
    (ready _ (stable (edit a j b) (j+1)))
  rw [later a j b,show edit a j b j=b by simp [edit]] at f
  rw [date,steps_add,steps_add]
  exact pair (d:=a j) (b:=b) (s:=prefixTape suffix (rules a (j+1)))
    (by unfold port;omega) v (Machine.Fixed.tickSame e _) d f

theorem single (j : Nat) (b : Bool) :
    steps (board (edit a j b) c) 8=
    RingScan.replace (steps (board a c) 8) (port j+17) (!b) :=
  rewrite a c (k:=0) (Nat.zero_le _) b

end Field.Write.Series

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
