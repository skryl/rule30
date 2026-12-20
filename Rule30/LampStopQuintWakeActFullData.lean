import Rule30.LampStopQuintWakeAct
import Rule30.LampStopQuintWakeSignal

/-!
A second programmable launch reaches all the way back to the
four-phase wake. The short plate changes at most two more opcode
sites. The next 848 sites contain ordinary stock for every input.
-/
namespace Rule30.LampStop.Quint.Wake.Act.Full
set_option Elab.async false
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

def extra : Op → Nat
  | 2 => 0x10000000000
  | 3 => 0x4000000000000000
  | 5 => 0x8000000000000
  | 8 => 0x10000000000000000
  | 9 => 0x100000000000000
  | 10 => 0x800000020000
  | 12 => 0x40000000000000
  | 14 => 0x10000000
  | _ => 0

def field := (western 0 19 >>> 252) <<< 252
def data (g : Op) (b c : Bool) := (Act.data g b c ^^^ extra g) ||| field

def indexBits : Nat := 0x75d659d265c649eab51e3912a586a92a
def out (g : Op) (b c : Bool) : Index :=
  ⟨(indexBits >>> (2*(4*g.val+2*b.toNat+c.toNat)))%4,by omega⟩

theorem low (g : Op) (b c : Bool) : lo (out g b c)=eval g b c := by
  revert g b c
  decide +kernel

theorem pins (g : Op) (b c : Bool) :
    (data g b c).testBit 9=b ∧ (data g b c).testBit 20=c := by
  revert g b c
  decide +kernel

theorem rest (g : Op) (b c : Bool) (n : Nat) (a : n≠9) (d : n≠20) :
    (data g b c).testBit n=(data g false false).testBit n := by
  simp only [data,Nat.testBit_or,Nat.testBit_xor,Act.rest _ _ _ _ a d]

def load (m : Nat) (g : Op) (b c : Bool) : Row := fun r =>
  if 60*↑m≤r ∧ r<60*↑m+1100 then
    (data g b c).testBit (r-60*↑m).toNat
  else stock 0 r

theorem installed (m : Nat) (g : Op) (b c : Bool) :
    Patch (load m g b c) (60*m) 1100 (data g b c) := by
  constructor
  · intro k i l
    rw [load,if_neg (by omega),←stock_shift m]
    unfold stock
    congr 1;omega
  intro k l
  rw [load,if_pos (by omega),show (60*↑m+↑k-60*↑m:Int).toNat=k by omega]

def valid (g : Op) (b c : Bool) : Bool :=
  travel (size b (out g b c)) (word b (out g b c)) 76 1100 (data g b c)

end Rule30.LampStop.Quint.Wake.Act.Full
