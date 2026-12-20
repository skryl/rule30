import Rule30.HiddenFollowRefireLogic

/-!
Another independently stored segment after the pivot. C is a fixed
choice between two 298-bit words. Both start ahead of the first
pulse, at the same ray, for every value of A and B.
-/
namespace Rule30.HiddenFollow.Loop.Refire.Station
open HiddenTile HiddenTile.Relay
open Gate (pivot)

def plate : Bool → Nat
  | false => 0x10dac9b436b26e78af1b9d6b26d0d471b4351c6e7884630e2118c3884630e2118c3884630e2
  | true => 0x275af150e2118cb884632e2118c38af150e2bc543884630e2118c3884630e2118c3884630e2

def packet (a b c : Bool) := 2^298*pivot.seed a b+plate c

def post (a b c d : Bool) := Cascade.change (play (packet a b c) 155) 389 d

def index (a b c d : Bool) : Nat :=
  match a,b,c,d with
  | false,false,false,false => 103
  | false,false,false,true => 14
  | false,false,true,false => 12
  | false,false,true,true => 53
  | false,true,false,false => 9
  | false,true,false,true => 96
  | false,true,true,_ => 58
  | true,false,false,false => 13
  | true,false,false,true => 115
  | true,false,true,false => 33
  | true,false,true,true => 53
  | true,true,_,false => 13
  | true,true,false,true => 9
  | true,true,true,true => 33

theorem fit : ∀ c, plate c<2^298 ∧ (plate c).testBit 144=c := by decide +kernel

theorem pins : ∀ a b c, (packet a b c).testBit 557=a ∧
    (packet a b c).testBit 411=b ∧ (packet a b c).testBit 144=c := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem final_check : ∀ a b c, accepts (packet a b c) (495+17*((a || b) && c).toNat)
    (index a b c (a || b)) 49=true ∧
    (play (packet a b c) 375).testBit 169=((a || b) && c) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem post_check : ∀ a b c d, accepts (post a b c d) (340+17*(d && c).toNat)
    (index a b c d) 204=true ∧ (play (post a b c d) 220).testBit 169=(d && c) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem late_check :
    accepts (Cascade.change (play (packet false false true) 375) 169 true) 120 44 424=true := by
  decide +kernel

end Rule30.HiddenFollow.Loop.Refire.Station
