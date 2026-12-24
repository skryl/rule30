import Rule30.BobbinRelayRailTwentyThreeStrikeDialTime
import Rule30.BobbinRelayRailTwentyThreeStrikeInput

/-! Along three adjacent rays, the first two samples do not depend on the bit being targeted. The target's response to its immediate neighbor can be tracked by one bit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Dial
variable {n t : Nat} {y : Row}

def dataAt (x : Row) (t : Nat) := sample x 0 t (-1)
def target (x : Row) (t : Nat) := sample x 0 t (-2)
def blank (n : Nat) (y : Row) (s : Bool) := row n y s false false

theorem update (x : Row) (t : Nat) :
    target x (t+1) = (target x t ^^ (dataAt x t || atPin x t)) := tick x 0 t (-2)

theorem sameCommand (n : Nat) (y : Row) (s a b : Bool) (t : Nat) :
    command (sample (row n y s a b) 0 t) = command (sample (blank n y s) 0 t) := by
  apply independent
  intro z e
  unfold blank row
  rw [if_pos (show (0:Int)<z-pin 0 by omega),if_pos (show (0:Int)<z-pin 0 by omega)]

theorem bits (n : Nat) (y : Row) (s a b : Bool) (t : Nat) :
    atPin (row n y s a b) t = atPin (blank n y s) t ∧
    dataAt (row n y s a b) t = (a ^^ dataAt (blank n y s) t) := by
  induction t with
  | zero =>
    exact ⟨rfl,by cases a <;> rfl⟩
  | succ t ih =>
    unfold atPin dataAt at *
    rw [(write _ _ _).1,(write (blank n y s) _ _).1,
      (write _ _ _).2,(write (blank n y s) _ _).2,ih.1,ih.2,
      sameCommand,Bool.xor_assoc]
    exact ⟨rfl,rfl⟩

def response (x : Row) : Nat → Bool
  | 0 => false
  | t+1 => response x t ^^ !atPin x t

private theorem localXor (a b w v h z : Bool) :
    ((w ^^ b ^^ (a && z)) ^^ ((a ^^ v) || h)) =
    ((w ^^ (v || h)) ^^ b ^^ (a && (z ^^ !h))) := by
  revert a b w v h z
  decide

theorem sensitivity (n : Nat) (y : Row) (s a b : Bool) (t : Nat) :
    target (row n y s a b) t =
      (target (blank n y s) t ^^ b ^^ (a && response (blank n y s) t)) := by
  induction t with
  | zero => cases a <;> cases b <;> rfl
  | succ t ih =>
    rw [update,update (blank n y s),response,ih,(bits _ _ _ _ _ _).1,
      (bits n y s a b t).2,localXor]

end Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
