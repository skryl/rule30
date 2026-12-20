import Rule30.GridRevisitVisitDispatchCarry

/-!
The conditional increment does not erase the unbounded operand. The final western suffix contains the selector, so even a post-run decoder needs no phase information from elsewhere on the board.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Dispatch

variable {x : Tape} {a n i k : Nat} {s b d c : Bool}

def recover (y : Tape) : Tape :=
  Rec.concat (code36 (y 0) false false).testBit 31
    (Repeat.unscan (Socket.data (y 0)).reverse y)

def retained (y : Tape) := decode 3 true (Logic.lead 10) (recover y)

theorem Pins.action (h : Pins x n s b d c) :
    drop (steps x 13) (n+31)=
      fillTrace (Socket.data c).reverse (drop x (n+31)) := by
  have f := h.transfer
  unfold Future at f
  rw [show (Socket.data c).length=13 by cases c <;> rfl] at f
  rw [Repeat.before,f]

theorem restore (h : Both x n 0 3 true (sum s k)) :
    recover (drop (steps x 23) (n+31))=drop (steps x 10) n := by
  have p := openPins h
  rw [show 23=10+13 from rfl,steps_add,recover,
    show drop (steps (steps x 10) 13) (n+31) 0=s from p.selector,
    p.action,Repeat.unpacked]
  funext j
  rw [Rec.concat]
  by_cases l : j<31
  · rw [if_pos l,drop,phaseHit h (epoch_eq s k) j (by omega)]
    have t : ∀s b d : Bool, ∀j : Fin 31,
        (code36 s false false).testBit j.val=(code36 s b d).testBit j.val := by
      decide +kernel
    exact t s _ _ ⟨j,l⟩
  rw [if_neg l,drop,drop,show n+31+(j-31)=n+j by omega]

theorem full (h : Both x n 0 3 true (sum s k)) (p : Nat) :
    retained (drop (steps x 23) (n+31)) p=sum s k%2^p := by
  rw [retained,restore h,Logic.record h 10 (by decide)]
  exact read _ _ _ _ _

theorem output (h : a+17+i=sum s k) (p : Nat) :
    retained (cells (input i a 3 true) (time i+23) (port i+31)) p=(a+17+i)%2^p := by
  have t := Logic.terminal i a 3 true
  rw [h] at t
  rw [cells_eq,steps_add,h]
  exact full t p

theorem quotient (h : a+17+i=sum s k) (p : Nat) :
    retained (cells (input i a 3 true) (time i+23) (port i+31)) (p+13)/8192=k%2^p := by
  rw [output h,h,sum,Nat.pow_add,show 2^13=8192 from rfl,Nat.mul_comm (2^p)]
  have l : which s<8192 := by cases s <;> decide
  rw [Nat.mod_mul_right_div_self,Nat.mul_add_div (by decide : 8192>0),
    Nat.div_eq_of_lt l,Nat.add_zero]

end Dispatch

end Rule30.Grid.Revisit.Visit
