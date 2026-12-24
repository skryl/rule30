import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankSense

/-! The loaded register keeps producing new, successively higher
taps on the very same orbit. Time 4t simply realigns the carrier. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
open Carrier (Agree ray background)
open Clock (Tap Returns)

variable {x : Row} {t n : Nat} {w : Nat → Bool} {q : Bool}

def later (x : Row) (t : Nat) := ray x (4*t)

def dest (x : Row) (t m : Nat) := rank (later x t) m

def fromTime (x : Row) (t m : Nat) := 4*t+ready (later x t) m

theorem alignedRow (h : installed x t n w q) : splitAtOne (later x t) := by
  have g := follows h (3*t)
  rw [show t+3*t=4*t by omega] at g
  have b : 1<tap n := inside defect _
  have e : ray background (phase t n w+3*t)=background := by
    rw [Carrier.add,aligned,←Carrier.add,show t+3*t=4*t by omega,period]
  refine ⟨?_,?_⟩
  · intro j l
    rw [later,g _ (by omega),defect.1.after _ _ l,e]
  rw [later,g _ (by omega)]
  have a := stays defect (phase t n w+3*t)
  rwa [e] at a

theorem known (h : installed x t n w q) : dest x t n=tap n := by
  have a : Returns (later x t) (↑(tap n)-1) 0 (span n) := by
    rw [Clock.Returns,later,Nat.zero_add,←Carrier.add,←Carrier.add,Nat.add_zero,
      show 4*t=t+3*t by omega]
    exact unchanged h _
  apply (clock (alignedRow h) n).found (lapse n) a
  rw [later,←Carrier.add,←Carrier.add,Nat.zero_add,
    show 4*t+(span n+span n)=t+(3*t+span n+span n) by omega,
    show 4*t+span n=t+(3*t+span n) by omega]
  change get x t n (3*t+span n+span n)≠get x t n (3*t+span n)
  rw [flips h (3*t+span n)]
  exact (show ∀a : Bool,(!a)≠a by decide) _

theorem beyond (h : installed x t n w q) {m : Nat} (a : n<m) : tap n<dest x t m := by
  rw [←known h]
  exact taller (alignedRow h) a

theorem deeper (h : installed x t n w q) (m : Nat) : dest x t m<dest x t (m+1) :=
  taller (alignedRow h) (Nat.lt_succ_self _)

structure Active (x : Row) (u j p : Nat) : Prop where
  zero : ray x u (↑j-1)=false
  lower : Agree (↑j-1) (ray x (u+p)) (ray x u)
  flip : ray x (u+p) j=(!ray x u j)

theorem active (h : installed x t n w q) (m u : Nat) (b : fromTime x t m≤u) :
    Active x u (dest x t m) (span m) := by
  have l : ready (later x t) m≤u-4*t := by unfold fromTime at b;omega
  have f := clock (alignedRow h) m
  have a := f.guard l
  have g := f.prior.later l
  have e := f.flip _ l
  have z := (show 4*t≤u by unfold fromTime at b;omega)
  rw [Clock.Returns,later,←Carrier.add,←Carrier.add,←Nat.add_assoc,Nat.add_sub_of_le z] at g
  rw [later,←Carrier.add,Nat.add_sub_of_le z] at a
  rw [later,←Carrier.add,←Carrier.add,←Nat.add_assoc,Nat.add_sub_of_le z] at e
  exact ⟨a,g,e⟩

theorem invert (h : installed x t n w q) (u : Nat) (b : t≤u) :
    ray x (u+span n) (tap n)=(!ray x u (tap n)) ∧
      Agree (↑(tap n)-1) (ray x (u+span n)) (ray x u) := by
  have a := flips h (u-t)
  have g := unchanged h (u-t)
  rw [get,get,←Nat.add_assoc,Nat.add_sub_of_le b] at a
  rw [Nat.add_sub_of_le b] at g
  exact ⟨a,g⟩

def source (x : Row) (u j : Nat) := ray x u (↑j-2)

theorem Active.write {u j p : Nat} (h : Active x u j p) :
    ray x (u+1) j=(ray x u j ^^ source x u j) := by
  rw [Carrier.advance,h.zero,localRule,Bool.false_or,Bool.xor_comm]
  rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank
