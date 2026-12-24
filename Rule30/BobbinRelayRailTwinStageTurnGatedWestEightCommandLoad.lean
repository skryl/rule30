import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandLift

/-!
A list of instructions is encoded solely in the finite western patch, independent of all eastern data.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def profile : List Op → Nat → Bool
  | [] => west
  | c::cs => pull (patch c (tag cs)) (profile cs)

def Ready (x : Row) (o : Int) (cs : List Op) := Edge x o (profile cs)

def load (cs : List Op) (x : Row) : Row :=
  fun i => if i<0 then profile cs (-1-i).toNat else x i

variable {x : Row} {o : Int} {c : Op} {cs : List Op}

theorem ready (cs : List Op) (x : Row) : Ready (load cs x) 0 cs := by
  intro i
  rw [load,if_pos (by omega),show ((-1:Int)-(0-1-↑i)).toNat=i by omega]

theorem fitted (cs : List Op) : Fits (profile cs) (tag cs) := by
  cases cs with
  | nil => exact finish
  | cons c cs =>
    intro i a
    have b := (pieces c.m c.u (tag cs)).2
    change patch c (tag cs)/2^9=state c.m at b
    have h := congrArg (fun v : Nat => v.testBit (7-i)) b
    change (patch c (tag cs)/2^9).testBit (7-i)=(state c.m).testBit (7-i) at h
    rw [Nat.testBit_div_two_pow,show 7-i+9=16-i by omega] at h
    rw [profile,pull,if_pos (by omega)]
    exact h

theorem read {i : Nat} (h : Ready x o (c::cs)) (a : i<9) :
    x (o-9+↑i)=(token c).testBit i := by
  have b := (pieces c.m c.u (tag cs)).1
  change patch c (tag cs)/2^8=token c at b
  rw [←b,Nat.testBit_div_two_pow,show o-9+↑i=o-1-↑(8-i : Nat) by omega]
  rw [h _,profile,pull,if_pos (by omega),show 16-(8-i)=i+8 by omega]

theorem consume (h : Ready x o (c::cs)) : Ready (Rule30.run x 8) (o-1) cs :=
  link h (fitted cs)

theorem bounded (cs : List Op) (h : Ready x o cs) :
    Same x (band o) (o-6-545*↑cs.length) := by
  induction cs generalizing x o with
  | nil =>
    intro i a
    simp at a
    rw [show i=o-1-↑(o-1-i).toNat by omega,onBand _ _ (by omega)]
    exact h _
  | cons c cs ih =>
    have g := retreat (ih (consume h))
    rw [List.length_cons,
      show o-6-545*↑(cs.length+1:Nat)=o-1-6-545*↑cs.length-544 by omega]
    exact g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
