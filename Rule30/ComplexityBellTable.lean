import Rule30.ComplexityBellSupply
import Rule30.ComplexityBinaryEnd

/-! A whole-row first-report printer in either address bit order.
The table has m+18 address digits. It supplies every cell, including
the receiver, the one western bit, and the outer zero padding. -/
namespace Rule30.Complexity.Packed.Binary.Patch.Race
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Rotor
set_option maxHeartbeats 4000000
set_option maxRecDepth 8200
set_option Elab.async false

variable {j n m : Nat} {v : List Bool} {f : Nat → Bool}

theorem fits (m : Nat) : Program.size (2^m)<2^(m+18) := by
  have h := (Program.costs (2^m)).1
  have a := Nat.two_pow_pos m
  rw [Nat.pow_add,show 2^18=262144 by decide]
  omega

theorem fields (v : List Bool) (h : j<Bell.start v.length) :
    Finger.board (v++[false]) (-↑j)=Finger.board v (-↑j) := by
  by_cases a : j<36
  · rw [Finger.header_fixed _ _ (by omega),Finger.header_fixed v _ (by omega)]
  unfold Bell.start at h
  let p := (j-36)/9586
  let r := (j-36)%9586
  have l : p<v.length := by unfold p;omega
  have g : p<(v++[false]).length := by rw [List.length_append];omega
  have e : r<9586 := by unfold r;omega
  rw [show j=36+9586*p+r by unfold p r;omega,
    inField _ _ _ g e,inField _ _ _ l e,List.getElem_append_left l]

def emit (low : Bool) (m : Nat) (f : Nat → Bool) (j : Nat) :=
  let n := 2^m
  if j<Bell.start n then Serial.printCell low m f j
  else if j<Program.size n then Bell.close n (j-Bell.start n)
  else decide (j=Program.size n)

def install (m : Nat) (g : Nat → Bool) : Row := fun p =>
  let d := (↑(Program.anchor (2^m)):Int)-p
  if 0≤d ∧ d.toNat<2^(m+18) then g d.toNat else false

theorem room (n : Nat) : Bell.start n<Program.size n := by
  unfold Bell.start Program.size Terminal.extent Program.wall
  omega

theorem emitted (low : Bool) (a : Prints f v) (e : v.length=2^m) (j : Nat) :
    emit low m f j=Bell.row v true (↑(Program.anchor v.length)-↑j) := by
  have b := room v.length
  simp only [emit,←e,Bell.row,Bell.edge]
  split
  next h =>
    rw [if_neg (by omega),Program.copied _ _ (by unfold Bell.start at h;omega),
      show (↑(Program.anchor v.length):Int)-↑j-↑(Program.anchor v.length)= -↑j by omega,
      Serial.emits,←e,Patch.all a,fields _ h]
  next h =>
    split
    next l => rw [if_neg (by omega),Bell.read v j (by omega) l]
    by_cases g : j=Program.size v.length
    · rw [if_pos (by omega),decide_eq_true g]
    rw [if_neg (by omega),Program.blank _ _ (.inl (by omega)),decide_eq_false g]

theorem physical (low : Bool) (a : Prints f v) (e : v.length=2^m) :
    install m (emit low m f)=Bell.row v true := by
  funext p
  have b := fits m
  simp only [install,←e] at b ⊢
  split
  next h =>
    rw [emitted low a e]
    congr 1
    omega
  rw [Bell.row,if_neg (by unfold Bell.edge;omega),Program.blank _ _ (by omega)]

theorem wins (low : Bool) (a : Prints f v) (e : v.length=2^m) :
    Bell.Wins (install m (emit low m f)) ↔ Program.bit v=false := by
  rw [physical low a e,Bell.win]

end Rule30.Complexity.Packed.Binary.Patch.Race
