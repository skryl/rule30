import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterPair
import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterAlarm

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A single initial carry bit decides between an arbitrarily delayed
underflow and silence forever on the alarm schedule. After the
first digit both carry markers represent false. Only the accumulated
pulse offset from that first addition distinguishes the two cases.
-/

namespace Field.Meter
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Pair

def operand (m : Nat) : Bits
  | 0 => false
  | 1 => false
  | j+2 => bits m (m+1) j

def start (m : Nat) (c : Bool) := tape (operand m) silent clock c

theorem changed (m : Nat) (c : Bool) :
    start m c 9=c ∧ RingScan.replace (start m false) 9 c=start m c := by
  refine ⟨by cases c <;> rfl,?_⟩
  have g (i : Fin 16) (v : Bool) :
      (if i.val=9 then v else (Field.head false).testBit i.val)=(Field.head v).testBit i.val := by
    decide +revert +kernel
  funext i
  rw [RingScan.replace,start,start,tape,tape,Rec.concat,Rec.concat]
  by_cases l : i<16
  · rw [if_pos l,if_pos l]
    exact g ⟨i,l⟩ c
  simp only [if_neg l,if_neg (by omega : i≠9)]

theorem site (x : Tape) (c : Bool) (j : Int) :
    row (RingScan.replace x 9 c) j=(if j= -9 then c else row x j) := by
  simp only [RingScan.row,RingScan.replace]
  (repeat' split) <;> first | rfl | omega

theorem cell (m : Nat) (c : Bool) (j : Int) :
    row (start m c) j=(if j= -9 then c else row (start m false) j) := by
  have g := site (start m false) c j
  rw [(changed m c).2] at g
  exact g

theorem exterior (m : Nat) (c : Bool) :
    Repeats (start m c) (16+800*(4*m+4)) 1600 := by
  apply period _ _ _ _ _ 2
  · intro j l
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2 k,operand,operand]
    simp [bits,show ¬k<2*m by omega,show ¬k<2*(m+(m+1)) by omega,
      show ¬k+2<2*m by omega,show ¬k+2<2*(m+(m+1)) by omega]
  · intro j _;rfl
  intro j _
  simp [clock]

theorem spent (m j : Nat) (c : Bool) : carries c (operand m) silent (j+1)=false := by
  induction j with
  | zero => cases c <;> rfl
  | succ j ih =>
    rw [carries,ih]
    cases operand m (j+1) <;> rfl

theorem high (m j : Nat) :
    out true (operand m) silent j=bits (m+1) (m+1) j := by
  match j with
  | 0 => rfl
  | 1 => simp [out,spent,operand,bits,show 1<2*(m+1) by omega];rfl
  | j+2 =>
    rw [out,spent]
    have g : operand m (j+2)=bits (m+1) (m+1) (j+2) := by
      simp only [operand,bits,show (j+2)%2=j%2 by omega]
      (repeat' split) <;> first | rfl | omega
    rw [g]
    cases bits (m+1) (m+1) (j+2) <;> rfl

theorem quiet (m : Nat) : ∀j,alarm (row (start m true)) j=false := by
  have e (j : Nat) : value (operand m) silent clock true j=
      value (bits (m+1) (m+1)) silent clock false j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [value,value,ih,high,answer]
  apply (infinite _ _ _ _).mpr
  intro j k l
  rw [high,e,←answer (bits (m+1) (m+1)) k]
  exact legal (Nat.le_refl _) j k l

theorem low (m j : Nat) :
    value (operand m) silent clock false (j+2)=
      value (bits m (m+1)) silent clock false j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    conv => lhs; rw [value,ih,answer,operand]
    conv => rhs; rw [value,answer]
    simp [clock]

theorem permitted (m : Nat) : Safe (bits m (m+1)) silent clock false (4*m+1) := by
  intro k l
  rw [level,answer]
  simp only [bits,clock,Legal]
  (repeat' split) <;> simp <;> omega

theorem fire (m : Nat) :
    (∀j<4*m+3,alarm (row (start m false)) j=false) ∧
      alarm (row (start m false)) (4*m+3)=true := by
  apply (first _ _ _ _ _).mpr
  constructor
  · intro j l
    match j with
    | 0 => intro h;cases h
    | 1 => intro _ h;cases h
    | j+2 =>
      rw [low,answer,operand,←answer (bits m (m+1)) j]
      have r : clock (j+2)=clock j := by simp [clock]
      rw [r]
      exact permitted m j (by omega)
  rw [show 4*m+3=4*m+1+2 by omega,low,level,answer,operand]
  simp [bits,clock,Legal,show (4*m+1)%2=1 by omega,show (4*m+1+2)%2=1 by omega,
    show ¬4*m+1<2*m by omega,show 4*m+1<2*(m+(m+1)) by omega]
  omega

end Pair
end Field.Meter

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
