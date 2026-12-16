import Rule30.HiddenTile

/-!
Two independent bits per moving packet. Changing the first bit
takes one physical cell at phase zero. In any arrangement the
packet returns after twelve ticks in the moving frame.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
open Ruler (frame)

abbrev Letter := Bool × Bool
abbrev Stream := Int → Letter

/-- One 24-bit half-packet, low bit east. -/
def tile (a : Bool) : Nat → Nat
  | 0 => if a then 0xa6d29b else 0xa6d29a
  | 1 => if a then 0x793de4 else 0x793de7
  | 2 => if a then 0x8fc23f else 0x8fc238
  | 3 => if a then 0xb04ec1 else 0xb04ec8
  | 4 => if a then 0x51f147 else 0x51f178
  | 5 => if a then 0xb616d8 else 0xb6168b
  | 6 => if a then 0x4a6929 else 0x4a69b4
  | 7 => if a then 0xf79fde else 0xf79e4f
  | 8 => if a then 0x08e023 else 0x08e3f0
  | 9 => if a then 0x3b20ec else 0x3b2c13
  | 10 => if a then 0xc5e317 else 0xc5d47c
  | _ => if a then 0x5a2d68 else 0x5a2d85

def bit (v : Letter) (t k : Nat) :=
  if k<24 then (tile v.1 (t%12)).testBit k
  else (tile v.2 ((t+6)%12)).testBit (k-24)

def near (v : Letter) (t k n : Nat) :=
  if n≤k then bit v t (k-n) else bit (false,false) t (48+k-n)

set_option maxHeartbeats 12000000 in
theorem rule : ∀ a b : Bool, ∀ t : Fin 12, ∀ k : Fin 48,
    bit (a,b) (t.val+1) k.val=localRule (near (a,b) t.val k.val 0)
      (near (a,b) t.val k.val 1) (near (a,b) t.val k.val 2) := by
  decide +kernel

theorem ends : ∀ a b : Bool, ∀ t : Fin 12, ∀ k : Fin 2,
    bit (a,b) t.val (46+k.val)=bit (false,false) t.val (46+k.val) := by
  decide +kernel

def sheet (f : Stream) (t : Nat) : Row :=
  fun i => bit (f (-i/48)) (t%12) (-i%48).toNat

theorem atNeighbor (f : Stream) (t : Nat) (i : Int) (n : Nat) (b : n≤2) :
    sheet f t (i+↑n)=near (f (-i/48)) (t%12) (-i%48).toNat n := by
  unfold sheet near
  split
  · rw [show -(i+↑n)/48= -i/48 by omega,
      show (-(i+↑n)%48).toNat=(-i%48).toNat-n by omega]
  let x := f (-(i+↑n)/48)
  let k : Fin 2 := ⟨(-i%48).toNat+2-n,by omega⟩
  have a := ends x.1 x.2 ⟨t%12,by omega⟩ k
  rw [show (-(i+↑n)%48).toNat=46+k.val by unfold k;simp;omega,
    show 48+(-i%48).toNat-n=46+k.val by unfold k;simp;omega]
  exact a

theorem idle (f : Stream) (t : Nat) : frame (sheet f 0) t=sheet f t := by
  induction t with
  | zero => exact Ruler.origin _
  | succ t ih =>
    funext i
    rw [HiddenTile.advance,ih]
    have r := rule (f (-i/48)).1 (f (-i/48)).2 ⟨t%12,by omega⟩ ⟨(-i%48).toNat,by omega⟩
    dsimp only at r
    rw [←atNeighbor f t i 0 (by decide),←atNeighbor f t i 1 (by decide),
      ←atNeighbor f t i 2 (by decide)] at r
    simp only [Int.natCast_zero,Int.add_zero,Int.natCast_one,show (↑(2:Nat):Int)=2 from rfl] at r
    rw [←r,sheet]
    simp only [bit,show (t%12+1)%12=((t+1)%12)%12 by omega,
      show (t%12+1+6)%12=((t+1)%12+6)%12 by omega]

end Rule30.Rotor.Front.Pair.Compass.CopperGuard.Carrier
