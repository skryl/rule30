import Rule30.BobbinRelayRailTwinStageRacePeriod
import Rule30.BobbinRelayRailTwinStageFiveBreak
import Rule30.BobbinRelayRailTwinStageFiveEmitCycle

/-!
Terminate any finite prefix of the recurring five-state program with its
usual emission word. The final operand can drive arbitrary downstream
stock. All earlier operands are fed back to the register on the same run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Source
open Five Five.Emit

def gate (a : State) : Break.Gate :=
  ⟨Five.code a,4,22,Emit.bits,5,Emit.result a,Emit.past⟩
theorem valid (a : State) : (gate a).Valid := by
  unfold Break.Gate.Valid
  decide +revert +kernel

def feed (s : Tape) : Nat → Tape
  | 0 => (gate 0).load s
  | r+1 => Emit.load (feed s r)

def input (s : Tape) (a : State) (r : Nat) :=
  Rec.concat (Nat.testBit 0) 2 (Rec.concat (Five.code a).testBit 4 (feed s r))

variable {x s : Tape} {n r : Nat} {a : State}

theorem entry (s : Tape) (a : State) (r : Nat) :
    Five.Holds (input s a r) 2 a ∧ drop (input s a r) 6=feed s r := by
  have h : drop (input s a r) 2=Rec.concat (Five.code a).testBit 4 (feed s r) := Rec.tail _ _ _
  exact Stage.unpack h

theorem skip (a : State) (r : Nat) : stateAt a (r+1)=stateAt (Emit.next a) r := by
  induction r with
  | zero => rfl
  | succ r ih => exact congrArg Emit.next ih

theorem prefixRun (hn : 2≤n) (h : Five.Holds x n a) (d : drop x (n+4)=feed s r) :
    Five.Holds (steps x (22*r)) (n+33*r) (stateAt a r) ∧
    drop (steps x (22*r)) (n+33*r+4)=(gate 0).load s := by
  induction r generalizing x n a with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨u,v⟩ := Emit.step (s:=feed s r) hn h d
    rw [show 22*(r+1)=22+22*r by omega,show n+33*(r+1)=n+33+33*r by omega,steps_add,skip]
    exact ih (by omega) u v

theorem release (hn : 2≤n) (h : Five.Holds x n a) (d : drop x (n+4)=(gate 0).load s) :
    steps x 14 (n+25)=Emit.out a ∧ drop (steps x 14) (n+26)=s := by
  obtain ⟨w,v⟩ := Break.Gate.run (valid a) hn h (s:=s) d
  have ok (u : State) : (Emit.result u).testBit 4=Emit.out u := by decide +revert +kernel
  exact ⟨(w 4 (by change 4<5;decide)).trans (ok a),v⟩

def bit (a : State) (r : Nat) := Emit.out (stateAt a r)

theorem contact (s : Tape) (a : State) (r : Nat) :
    steps (input s a r) (Emit.time r) (Emit.ray r)=bit a r ∧
    drop (steps (input s a r) (Emit.time r)) (Emit.ray r+1)=s := by
  obtain ⟨u,v⟩ := entry s a r
  obtain ⟨u,v⟩ := prefixRun (by decide) u v
  rw [Emit.time,steps_add]
  exact release (by omega) u v

theorem pin (s : Tape) (a : State) (r : Nat) :
    Rule30.run (row (input s a r)) (Emit.time r) (Emit.site r)=bit a r := by
  have h := (contact s a r).1
  rw [←run_eq] at h
  simpa only [atTime,Cascade.frame,Int.zero_add,Emit.site] using h

theorem same (s : Tape) (a b : State) (r : Nat) :
    drop (input s a r) 6=drop (input s b r) 6 :=
  (entry s a r).2.trans (entry s b r).2.symm

end Source
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
