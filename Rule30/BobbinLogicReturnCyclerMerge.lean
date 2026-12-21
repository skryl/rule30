import Rule30.BobbinLogicReturnCyclerRelayDispatch

/-!
A shared sequence of entering phases turns a run of 1s and a run of 4s
into one homogeneous register. Each preceding three sweeps at phase 4
increase the weight of a 4 by one. All identities are on actual FIFO
descendants and preserve the entering phases, so independent operands
may occur in any order.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
open Action (rep)
open Drift (Sends)
open Reel (ticks)

set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 15000000

def collapse : Tape := [3,2,4,4,4,4,4,4,3,2,4,4,4,1,3,4,4,1,0,4,4,4,4,4,4,4,4,4,4,4,4,4,1,4,4,4,4,1,1,4,4,4,4,4,4,4,4,4,1,0,4,4,4,3,3,2,4,4,4,4,4,4,3,3,3]

theorem one : Sends collapse [1] collapse [1] := by
  apply Reel.sound
  decide +kernel

theorem two : Sends collapse [4] collapse [1,1] := by
  apply Reel.sound
  decide +kernel

def age (j : Nat) := rep [4,4,4] j

theorem ageSize (j : Nat) : (age j).length = 3*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [age,Action.rep.back,←age,List.length_append,ih,Nat.mul_succ]
    rfl

theorem hold (j : Nat) : Sends (age j) [1] (age j) [1] := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [age,Action.rep.back,←age]
    exact ih.thenRun ⟨rfl,rfl⟩

theorem grow (j : Nat) : Sends (age j) [4] (age j) (ticks 1 j ++ [4]) := by
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    have a : Sends [4,4,4] [1] [4,4,4] [1] := ⟨rfl,rfl⟩
    have b : Sends [4,4,4] [4] [4,4,4] [1,4] := ⟨rfl,rfl⟩
    rw [age,Action.rep.back,←age,Reel.ticks_add,List.append_assoc]
    exact ih.thenRun ((Reel.copies a j).join b)

def route (j : Nat) := [0,4] ++ age j ++ collapse ++ [3]

theorem duration (j : Nat) : (route j).length = 68+3*j := by
  rw [route,List.length_append,List.length_append,List.length_append,ageSize,
    show collapse.length=65 from rfl]
  simp only [List.length_cons,List.length_nil]
  omega

theorem carry (j : Nat) : Sends (route j) [2] (route j) [0] := by
  have a : Sends [0,4] [2] [0,4] [1] := ⟨rfl,rfl⟩
  have b : Sends [3] [1] [3] [0] := ⟨rfl,rfl⟩
  exact ((a.thenRun (hold j)).thenRun one).thenRun b

theorem scale (j : Nat) : Sends (route j) [0] (route j) (ticks 0 (j+2)) := by
  have a : Sends [0,4] [0] [0,4] [4] := ⟨rfl,rfl⟩
  have b : Sends [3] [1] [3] [0] := ⟨rfl,rfl⟩
  have h : Sends collapse (ticks 1 j ++ [4]) collapse (ticks 1 (j+2)) := by
    rw [Reel.ticks_add]
    exact (Reel.copies one j).join two
  exact ((a.thenRun (grow j)).thenRun h).thenRun (Reel.copies b (j+2))

theorem product (j y : Nat) : Sends (route j) (ticks 0 y) (route j) (ticks 0 ((j+2)*y)) := by
  rw [ticks,ticks,Action.rep.mul]
  exact Scale.copies (scale j) y

theorem affine (j x y : Nat) :
    Sends (route j) (ticks 2 x ++ ticks 0 y) (route j) (ticks 0 (x+(j+2)*y)) := by
  rw [Reel.ticks_add]
  exact (Reel.copies (carry j) x).join (product j y)

theorem reverse (j x y : Nat) :
    Sends (route j) (ticks 0 y ++ ticks 2 x) (route j) (ticks 0 (x+(j+2)*y)) := by
  rw [Nat.add_comm x,Reel.ticks_add]
  exact (product j y).join (Reel.copies (carry j) x)

def letters : List Bool → Tape
  | [] => []
  | b::v => (if b then 0 else 2) :: letters v

def weight (j : Nat) : List Bool → Nat
  | [] => 0
  | b::v => (if b then j+2 else 1) + weight j v

theorem mixed (j : Nat) (v : List Bool) :
    Sends (route j) (letters v) (route j) (ticks 0 (weight j v)) := by
  induction v with
  | nil => exact Sends.empty _
  | cons b v ih =>
    rw [letters,weight,Reel.ticks_add]
    cases b
    · exact (carry j).join ih
    · exact (scale j).join ih

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Merge
