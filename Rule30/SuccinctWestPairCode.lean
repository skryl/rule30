import Rule30.SuccinctWestDockAlarm

/-! A launch with only two adjacent literal sites on *one* rigid
periodic background. In the eastbound frame, eleven sites completely
return at a common period for all four assignments. -/
namespace Rule30.Succinct.West.Wave.Pair
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 4096

def supply := pattern 4 26
def pulse (a : Nat) := join 1 11 a (Dock.sheet 5 >>> 23)
def seed (u v : Bool) := 378+512*u.toNat+1024*v.toNat

def cycle : Bool → Bool → Nat
  | false,false => 0x2be580a397d2b459ca097b2bc584a317c2b6598a017a
  | false,true => 0xac75deb6d79ac35d2b757aac75deb6d79ac35d2b757a
  | true,false => 0x6b4da5a437a6b4da5a437a6b4da5a437a6b4da5a437a
  | true,true => 0xef5debbd77aef5debbd77aef5debbd77aef5debbd77a

def code (u v : Bool) (k : Nat) := (cycle u v >>> (11*(k%16))) % 2048

theorem initial : ∀u v,code u v 0=seed u v ∧ code u v 16=seed u v := by
  decide +kernel

theorem pins : ∀u v,∀i : Fin 11,
    (seed u v).testBit i.val =
    (if i.val=9 then u else if i.val=10 then v else pattern 4 15 ↑i.val) := by
  decide +kernel

theorem unchanged : ∀i : Fin 11,(seed true true).testBit i.val=pattern 4 15 ↑i.val := by
  decide +kernel

theorem steps : ∀u v,∀i : Fin 16,
    evolve (pulse (code u v i.val)) 536 % 2048=code u v (i.val+1) := by
  decide +kernel

def near (u v : Bool) := evolve (pulse (seed u v)) 234

theorem early : ∀u v,∀j : Fin 11,¬∀i : Fin 5,
    (evolve (near u v) j.val).testBit (11-j.val+i.val)=false := by
  decide +kernel

theorem later : ∀u v, ∀i : Fin 5,
    (evolve (near u v) 11).testBit i.val=((u && v) && (11:Nat).testBit i.val) := by
  decide +kernel

end Rule30.Succinct.West.Wave.Pair
