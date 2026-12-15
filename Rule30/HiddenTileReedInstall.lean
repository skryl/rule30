import Rule30.HiddenTileReedTrace
import Rule30.CompassQueueFlareRetryRead

/-! A single common spacer and pulse apply to every input. Only
the 37-bit Queue field changes. -/
namespace Rule30.HiddenTile.Reed
open Rotor.Front.Pair.Compass.Queue.Flare.Retry (input fuel second)

def seed (a b : Bool) := 0x73a486029c7 + 2^45 * fuel a b
def start (a b : Bool) := row (seed a b)
def install := code (fun w => seed (w.head?.getD false) (w[1]?.getD false))

def delay (a b : Bool) : Nat :=
  if a then (if b then 112 else 98) else (if b then 476 else 210)

variable (a b : Bool)

theorem placed : install.row (input a b)=start a b := encoded _ _

theorem sameLow (i : Int) (l : i<45) : start a b i=start false false i := by
  rw [start,start,row,row]
  split
  · rfl
  have e : seed a b%2^45=seed false false%2^45 := by
    cases a <;> cases b <;> decide
  have v := congrArg (fun z : Nat => z.testBit i.toNat) e
  simp only [Nat.testBit_mod_two_pow,decide_eq_true (by omega : i.toNat<45),
    Bool.true_and] at v
  exact v

theorem toggle {z y j : Nat} (h : y=z ^^^ 2^j) : Mast.flip (row z) j=row y := by
  funext i
  rw [Mast.flip,row,row,h]
  by_cases g : i=↑j
  · rw [if_pos g,if_neg (by omega),if_neg (by omega),Nat.testBit_xor,
      Nat.testBit_two_pow,decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg g]
  split
  · rfl
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (by omega),Bool.xor_false]

theorem oneBit : Mast.flip (start a false) (45+↑(second a))=start a true := by
  rw [show (45:Int)+↑(second a)=↑(45+second a:Nat) by omega]
  exact toggle (by cases a <;> decide)

theorem firstBit : Mast.flip (start true true) 77=start false true :=
  toggle (j:=77) (by decide)

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 5000 in
theorem checkedEntry :
    ∀ a b : Bool,pass a b 0 (seed a b) (delay a b)=true := by
  decide +kernel

theorem stored : Transcript a b (start a b) 0 (delay a b) :=
  (installed _).accept (by decide) (checkedEntry a b)

end Rule30.HiddenTile.Reed
