import Rule30.LampStopCarrier29RimQuarterDuetBridgeStock

/-! A fixed periodic supply after any one initialization. Every selected
bank reaches the same interface, with the preceding register left to
finish its own arithmetic on earlier rays. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge
open Rearm (Machine West)

def value (a : Bank) (r : Nat) : Nat → Nat
  | 0 => r
  | j+1 => Return.update a (value a r j)

def phase (d : Bool) : Nat → Bool
  | 0 => d
  | _+1 => false

def clockAt (d : Bool) (a : Bank) : Nat → Nat
  | 0 => 0
  | j+1 => clockAt d a j+elapsed (phase d j) a

def rowAt (x : Row) (d : Bool) (a : Bank) (j : Nat) := frame x (clockAt d a j)
def rayAt (n : Nat) (a : Bank) (j : Nat) := n+span a*j
def supply (d : Bool) (a : Bank) := place d a (stock a)

theorem timeLaw (d : Bool) (a : Bank) (j : Nat) :
    clockAt d a (j+1)=elapsed d a+elapsed false a*j := by
  induction j with
  | zero => rw [clockAt,clockAt,phase,Nat.zero_add,Nat.mul_zero,Nat.add_zero]
  | succ j ih => rw [clockAt,phase,ih,Nat.mul_succ,Nat.add_assoc]

theorem enter (a : Bank) : supply false a=stock a := (replenish a).symm

variable {x : Row} {d : Bool} {n r u : Nat} {a : Bank}

theorem onward (h : Machine x n (code d r) (supply d a)) (j : Nat) :
    Machine (rowAt x d a j) (rayAt n a j)
      (code (phase d j) (value a r j)) (supply (phase d j) a) := by
  induction j with
  | zero =>
    rw [rowAt,clockAt,Ruler.origin,rayAt,Nat.mul_zero,Nat.add_zero,phase,value]
    exact h
  | succ j ih =>
    have z := (preserve (s:=stock a) (a:=a) ih).2.2
    rw [rowAt,clockAt,Ruler.add,phase,value,enter,rayAt,Nat.mul_succ,←Nat.add_assoc]
    exact z

/-- Earlier timestamps may overlap many later updates. -/
theorem visit (h : Machine x n (code d r) (supply d a)) (j : Nat) :
    let z := rowAt x d a j
    let m := rayAt n a j
    let f := phase d j
    let v := value a r j
    Cue (frame z (base f)) (m+9717) v (!f) true (Sensor.state false) ∧
    frame z (moment f 0) (-↑(m+9727:Nat))=decide (0<v) ∧
    Machine (rowAt x d a (j+1)) (rayAt n a (j+1)) (code false (Return.update a v)) (stock a) := by
  have z := preserve (s:=stock a) (a:=a) (onward h j)
  refine ⟨z.1,z.2.1,?_⟩
  rw [rowAt,clockAt,Ruler.add,rayAt,Nat.mul_succ,←Nat.add_assoc]
  exact z.2.2

theorem restart (h : Machine x n (code d r) (supply d a)) (j : Nat) :
    let z := rowAt x d a j
    let m := rayAt n a j
    let f := phase d j
    let v := value a r j
    let y := frame (probe z m f true) (cost a)
    let v' := Return.tally (!decide (0<v)) a
    ∀i, Machine (rowAt y false a i) (rayAt (m+span a) a i)
      (code false (value a v' i)) (stock a) := by
  have g := diagnostic (s:=stock a) (a:=a) (onward h j)
  rw [←enter] at g
  dsimp only
  intro i
  have u := onward g i
  rw [show phase false i=false by cases i <;> rfl,enter] at u
  exact u

/-- A repeated bank can only assign the two programmed tallies. No
magnitude information bypasses the sign in this transition equation. -/
theorem bounded (a : Bank) (r j : Nat) :
    value a r (j+1)=Return.tally false a ∨ value a r (j+1)=Return.tally true a := by
  rw [value,Return.update]
  cases decide (0<value a r j)
  · exact Or.inl rfl
  exact Or.inr rfl

theorem forget (a : Bank) {r q : Nat} (h : decide (0<r)=decide (0<q)) (j : Nat) :
    value a r (j+1)=value a q (j+1) := by
  induction j with
  | zero => rw [value,value,value,value,Return.update,Return.update,h]
  | succ j ih => exact congrArg (Return.update a) ih

/-- If the supply repeats after a positive shift, its *initial spatial
row* is ultimately periodic. The bound concerns a fixed controller. -/
theorem tail (h : Machine (frame x u) n (code false r) (stock a)) :
    Diagonal.Packets.Spatial.Repeats x (-↑(n+span a:Nat)) (2^(2*(u+elapsed false a))) := by
  have g := h
  rw [replenish a] at g
  have f := (preserve (s:=stock a) (a:=a) g).2.2
  rw [←Ruler.add] at f
  apply Diagonal.Packets.Spatial.Determined.repeats
  apply Diagonal.Packets.Spatial.determines (d:=span a) (s:=u)
    (by unfold span;omega) (by unfold span elapsed moment cost;rw [show date false 0=6980 by rfl];omega)
  intro i l
  have v := congrFun (f.west.trans h.west.symm) (-i-↑(n+span a:Nat)).toNat
  change frame x (u+elapsed false a) (-↑(n+span a+(-i-↑(n+span a:Nat)).toNat:Nat))=
    frame x u (-↑(n+(-i-↑(n+span a:Nat)).toNat:Nat)) at v
  rw [show (-↑(n+span a+(-i-↑(n+span a:Nat)).toNat:Nat):Int)=i by omega,
    show (-↑(n+(-i-↑(n+span a:Nat)).toNat:Nat):Int)=i+↑(span a) by omega] at v
  exact v

end Adjust.Quarter.Duet.Bridge
end Rule30.LampStop.Carrier29.Rim
