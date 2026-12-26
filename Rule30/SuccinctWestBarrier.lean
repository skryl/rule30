import Rule30.BobbinRelayRailTwinStageTurnGatedWestEight
import Rule30.Locality

/-! A repeating 67-cell strip can prevent a more distant operand
from reaching a receiver travelling one cell west per eight ticks.
The eastern continuation is unrestricted, at every distance. -/
namespace Rule30.Succinct.West.Barrier
open Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

def ribbon (a : Nat) (x : Row) (o : Int) : Prop :=
  ∀k i : Nat,i<67 → x (o-67*↑k-67+↑i)=a.testBit i

def frame (a v : Nat) := join 1 67 a (join 1 67 a v)

def test (a : Nat) := ∀v : Fin 128,
  (evolve (frame a v.val) 8 >>> 58)%2^67=a

def amber := 0x552f46a3a9e2150cc
def blue := 0x55a571b9acbbd5e16

theorem first : test amber := by unfold test;decide +kernel
theorem second : test blue := by unfold test;decide +kernel

variable {o : Int} {x y : Row} {a : Nat}

theorem left (b c : Nat) {i : Nat} (h : i<67) :
    (join 1 67 b c).testBit i=b.testBit i := by
  simpa only [bit,Nat.one_mul,Nat.add_zero] using
    join_left (L:=1) (j:=0) (x:=b) (y:=c) (by decide) h

theorem right (b c : Nat) {i : Nat} (h : 67≤i) :
    (join 1 67 b c).testBit i=c.testBit (i-67) := by
  simpa only [bit,Nat.one_mul,Nat.add_zero] using
    join_right (L:=1) (j:=0) (x:=b) (y:=c) h

theorem cover (h : ribbon a x o) (k i : Nat) (l : i<141) :
    (frame a (word x (o-67*↑k) 7)).testBit i=x (o-67*↑k-134+↑i) := by
  rw [frame]
  by_cases r : i<67
  · rw [left _ _ r,←h (k+1) i r]
    congr 1
    omega
  rw [right _ _ (by omega)]
  by_cases s : i-67<67
  · rw [left _ _ s,←h k _ s]
    congr 1
    omega
  rw [right _ _ (by omega),takeWord _ _ _ _ (by omega)]
  congr 1
  omega

theorem advance (p : test a) (h : ribbon a x o) :
    ribbon a (run x 8) (o-1) := by
  intro k i l
  let v : Fin 128 := ⟨word x (o-67*↑k) 7,pack_lt _ _⟩
  have e := congrArg (fun w => Nat.testBit w i) (p v)
  simp only [Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,Nat.testBit_shiftRight] at e
  have b := clock x (o-67*↑k-134) _ _ (cover h k) 8 (58+i) (by omega)
  rw [show o-1-67*↑k-67+↑i=o-67*↑k-134+↑(58+i:Nat)+↑(8:Nat) by omega,←b]
  exact e

theorem forever (p : test a) (h : ribbon a x o) (k : Nat) :
    ribbon a (run x (8*k)) (o-↑k) := by
  induction k with
  | zero => simpa [Rule30.run] using h
  | succ k ih =>
    rw [Nat.mul_succ,run_add,show o-↑(k+1:Nat)=o-↑k-1 by omega]
    exact advance p ih

theorem agree (h : ribbon a x o) (g : ribbon a y o) (i : Int) (l : i<o) :
    x i=y i := by
  let n := (o-1-i).toNat
  have z : n%67<67 := Nat.mod_lt n (by decide)
  have b : i=o-67*↑(n/67)-67+↑(66-n%67:Nat) := by unfold n;omega
  rw [b,h _ _ (by omega),g _ _ (by omega)]

/-- Every tick is covered. At phase zero the last guaranteed site is
o-k-1. Before the next return the cone may cost seven more cells. -/
theorem isolation (p : test a) (h : ribbon a x o) (g : ribbon a y o)
    (k j : Nat) (i : Int) (l : i+↑j<o-↑k) :
    run x (8*k+j) i=run y (8*k+j) i := by
  rw [run_add,run_add]
  apply light_cone
  exact fun s _ u => agree (forever p h k) (forever p g k) s (by omega)

end Rule30.Succinct.West.Barrier
