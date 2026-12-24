import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLanes

/-!
Eight packed Rule 30 steps on the 65,536 physical cones.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def fixed (i : Nat) := if (13318 : Nat).testBit i then ones side else 0

def initial := join side 16 (bank fixed 16) (bank (fun i => striped i 16) 16)

def batch : Nat → Nat
  | 0 => initial
  | t+1 => update side (batch t)

def fresh (i : Nat) := batch 8 >>> (side*(i+7))

variable {j : Nat}

theorem first (h : j<side) (i : Nat) (a : i<32) :
    bit side initial i j=(joinWord j).testBit i := by
  by_cases g : i<16
  · have q := join_left (L:=1) (j:=0) (x:=13318) (y:=j) (by decide) g
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [initial,join_left h g,bankBit _ h _ _ g,joinWord,q,fixed]
    cases e : (13318 : Nat).testBit i <;> simp [h]
  have q := join_right (L:=1) (j:=0) (x:=13318) (y:=j) (show 16≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at q
  rw [initial,join_right (by omega),bankBit _ h _ _ (by omega),joinWord,q]
  exact stripe _ _ _ (by omega) h

theorem later (h : j<side) (t i : Nat) (a : i+2*t<32) :
    bit side (batch t) i j=(evolve (joinWord j) t).testBit i := by
  induction t generalizing i with
  | zero => exact first h _ (by omega)
  | succ t ih =>
    have q := update_bit (L:=1) (i:=i) (j:=0) (evolve (joinWord j) t)
    simp only [bit,Nat.one_mul,Nat.add_zero] at q
    rw [batch,update_bit,evolve,q,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem freshBit (h : j<side) (i : Nat) (a : i<9) :
    (fresh i).testBit j=(advance j).testBit i := by
  rw [fresh,Nat.testBit_shiftRight,advance,Nat.testBit_shiftRight,
    Nat.add_comm i 7]
  exact later h _ _ (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
