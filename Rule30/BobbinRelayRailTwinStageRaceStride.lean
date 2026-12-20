import Rule30.BobbinRelayRailTwinStageRacePlain
import Rule30.BobbinRelayRailTwinStageFiveProgram

/-!
Each block uses an actual generated operand for the feedback branch,
then two swaps, 163 three-cycles and one independently selectable branch.
Its duration exceeds one observation interval by precisely 15 ticks.
The last emission enters homogeneous stock in place of another round.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


namespace Stride
open Five.Emit

def pad (b : Bool) : Five.Block :=
  [.tri,.swap,.tri,.swap] ++ List.replicate 161 .tri ++ [.branch b]
def fresh (a : State) := Five.f 3 4 4 0 4 a
def next (a : State) (b : Bool) := (Five.Op.branch b).eval (fresh a)
def state : State → List Bool → State
  | a,[] => a
  | a,b::w => state (next a b) w
def bit (a : State) (w : List Bool) := Five.Emit.out (state a w)

theorem pad_ok (b : Bool) (a : State) :
    Five.ticks (pad b)=1988 ∧ Five.span (pad b)=2819 ∧
    Five.apply (pad b) (Five.Emit.next a)=next a b := by
  decide +revert +kernel

def feed : List Bool → Tape
  | [] => (Source.gate 0).load (supply 0)
  | b::w => Five.Emit.load (Five.load (pad b) (feed w))
def input (a : State) (w : List Bool) :=
  Rec.concat (Nat.testBit 0) 2 (Rec.concat (Five.code a).testBit 4 (feed w))

variable {x : Tape} {n : Nat} {a : State} {w : List Bool}

theorem entry (a : State) (w : List Bool) :
    Five.Holds (input a w) 2 a ∧ drop (input a w) 6=feed w := by
  have h : drop (input a w) 2=Rec.concat (Five.code a).testBit 4 (feed w) := Rec.tail _ _ _
  exact Stage.unpack h

theorem execute (hn : 2≤n) (h : Five.Holds x n a) (d : drop x (n+4)=feed w) :
    Five.Holds (steps x (2010*w.length)) (n+2852*w.length) (state a w) ∧
    drop (steps x (2010*w.length)) (n+2852*w.length+4)=feed [] := by
  induction w generalizing n x a with
  | nil => exact ⟨h,d⟩
  | cons b w ih =>
    obtain ⟨e,q⟩ := Five.Emit.step (s:=Five.load (pad b) (feed w)) hn h d
    have z := Five.run (pad b) (by omega) e q
    obtain ⟨t,p,r⟩ := pad_ok b a
    rw [t,p,r,←steps_add,show 22+1988=2010 by decide,show n+33+2819=n+2852 by omega] at z
    rw [List.length_cons,show 2010*(w.length+1)=2010+2010*w.length by omega,
      show n+2852*(w.length+1)=n+2852+2852*w.length by omega,steps_add,state]
    exact ih (by omega) z.1 z.2

def time (k : Nat) := 2010*k+14
def ray (k : Nat) := 2+2852*k+25
def site (k : Nat) : Int := ↑(time k)-↑(ray k)

theorem contact (a : State) (w : List Bool) :
    steps (input a w) (time w.length) (ray w.length)=bit a w ∧
    drop (steps (input a w) (time w.length)) (ray w.length+1)=supply 0 := by
  obtain ⟨u,v⟩ := entry a w
  obtain ⟨u,v⟩ := execute (by decide) u v
  rw [time,steps_add]
  exact Source.release (by omega) u v

theorem signal (a : State) (w : List Bool) :
    Rule30.run (row (input a w)) (time w.length) (site w.length)=bit a w := by
  have h := (contact a w).1
  rw [←run_eq] at h
  simpa only [atTime,Cascade.frame,Int.zero_add,site] using h

end Stride
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
