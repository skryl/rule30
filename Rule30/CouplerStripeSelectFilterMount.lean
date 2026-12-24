import Rule30.CouplerStripeSelectFilterSync

/-! Align the first output of the last instruction two rays west of a chosen register. The lower register presentation depends only on its own word, the program and the clock phase. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order (shift translate)
open Strip.Head.Train.Compare.Order.Bridge.Bank (tap phase)
open Rule30.WriteChain.Bank

def prefixRow (t n : Nat) (w : Nat → Bool) :=
  shift (ray Strip.Head.Train.Compare.Order.Bridge.Bank.seed (phase t n w)) (↑(tap n)-3)

def move (t n : Nat) : Int := 2*↑t-(↑(tap n)-3)

def mount (t n : Nat) (w : Nat → Bool) (v x : Row) : Row :=
  shift (joined (prefixRow t n w) t v x) (move t n)

variable {x v : Row} {t n : Nat} {w : Nat → Bool} {a b : Bool}

theorem shifted (t n : Nat) (w : Nat → Bool) (v x : Row) (i : Int) :
    ray (mount t n w v x) t i=
      right (joined (prefixRow t n w) t v x) t (i-(↑(tap n)-3)) := by
  rw [mount,translate,shift,move,Switch.Register.west]
  congr 1
  omega

theorem enter (w : Nat → Bool) (n : Nat) (e : ∀i,i<t → trace x i=trace v i)
    (f : right x t 1=a ∧ right x t 2=false ∧ right x t 3=b) :
    Query.At (mount t n w v x) t n w a false b := by
  constructor
  · intro i l
    rw [shifted,past _ e _ (by omega),prefixRow,shift,
      show (↑(tap n):Int)-3+(i-(↑(tap n)-3))=i by omega]
  · rw [shifted,show (↑(tap n):Int)-2-(↑(tap n)-3)=1 by omega,
      copy _ _ _ _ _ 1 (by decide),f.1]
  · rw [shifted,show (↑(tap n):Int)-1-(↑(tap n)-3)=2 by omega,
      copy _ _ _ _ _ 2 (by decide),f.2.1]
  rw [shifted,show (↑(tap n):Int)-(↑(tap n)-3)=3 by omega,
    copy _ _ _ _ _ 3 (by decide),f.2.2]

theorem high (t n : Nat) (w : Nat → Bool) (v x : Row) (u : Nat) (j : Int) (l : 0<j) :
    right (mount t n w v x) u (j-move t n)=right x u j := by
  rw [Switch.Register.west,mount,translate,shift,
    show move t n+(j-move t n+2*↑u)=j+2*↑u by omega,←Switch.Register.west,
    copy _ _ _ _ _ _ l]

theorem constant (t n : Nat) (w : Nat → Bool) (v x y : Row) (i : Int)
    (l : i≤ -move t n) : mount t n w v x i=mount t n w v y i := by
  rw [mount,mount,shift,shift,joined,joined,
    Strip.Head.Train.Compare.Order.Bridge.join,
    Strip.Head.Train.Compare.Order.Bridge.join,if_pos (by omega),if_pos (by omega)]

end Rule30.WriteChain.Select.Filter
