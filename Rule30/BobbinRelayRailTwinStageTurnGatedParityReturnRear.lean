import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturn

/-!
The predecessor of the receiver after all rear pulses has a certified Gate word.
Reversal here describes the actual word and is never fed into the automaton.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pick (j : Nat) (b c : Bool) := entry b c (odd j)
def age (j : Nat) (b c : Bool) := 15*j+(pick j b c).lag

variable {x z : Tape} {n i j : Nat} {a : Trace} {b c : Bool}

theorem peel (h : At x n a) (f : fillTrace a z=drop x n) :
    drop (passes x a.length) n=z := by
  have e := Repeat.before (passes x a.length) n a.length
  rw [cancel,h,←f] at e
  have t := congrArg (Repeat.unscan a) e
  rw [Repeat.unpacked,Repeat.unpacked] at t
  exact t.symm

theorem many (j : Nat) (p : Bool) :
    fillTrace (train pulse [] j) (strip p)=strip (p ^^ odd j) := by
  induction j with
  | zero => cases p <;> rfl
  | succ j ih =>
    rw [train,fill_append,ih,onPulse,flip]
    cases p <;> cases odd j <;> rfl

theorem train_tail (j : Nat) (a : Trace) :
    train pulse a j=train pulse [] j++a := by
  induction j with
  | zero => rfl
  | succ j ih => rw [train,ih,train,List.append_assoc]

theorem rear (h : At x n (train pulse (residual b c) j)) (d : drop x n=strip false) :
    drop (passes x (age j b c)) n=tape (pick j b c) := by
  rw [train_tail] at h
  obtain ⟨u,t⟩ := At.take h
  have g : (train pulse [] j).length=15*j := by
    rw [train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero]
  have v : drop (passes x (train pulse [] j).length) n=strip (odd j) :=
    peel u (by rw [many,Bool.xor_self,d])
  rw [g] at v t
  have y := List.take_append_drop (entry b c (odd j)).lag (residual b c)
  rw [←y] at t
  have w := peel (At.take t).1 ((maps b c (odd j)).trans v.symm)
  rw [show ((residual b c).take (entry b c (odd j)).lag).length=(pick j b c).lag from
    (limits b c (odd j)).2.2.2.2.1,←passes_add] at w
  exact w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
