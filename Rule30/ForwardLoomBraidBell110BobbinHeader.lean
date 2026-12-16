import Rule30.ForwardLoomBraidBell110LadderFamily
import Rule30.ForwardLoomBobbinDepth

namespace Rule30.ForwardLoom.Bobbin.Port
open Rule30.HiddenTile
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rule30.ForwardLoom.Braid.Bell110Dock
open Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.ForwardLoom.Braid.Bell110Dock.East.Link (Ladder.install)

open Watched.Control.Motion.Vault (Ray.walk)

def header := 0xc0881
def program := Fast.raw source
def field (w : Word) : Row := fun j => if j<↑w.length then w[j.toNat]?.getD false
  else header.testBit (j-↑w.length).toNat
def row (west : Row) (w : Word) : Row := fun j => if j<0 then west j else field w j
def drains (w : Word) := ∃t,line source w t=[]

theorem fixedLength : program.length=21 := by decide +kernel
theorem contents : (List.ofFn fun i : Fin program.length => header.testBit i.val)=program :=
  by decide +kernel
theorem beats : Ray.walk header 256=header := by decide +kernel

theorem input (w : Word) (i : Nat) (h : i<w.length) :
    field w i=w[i] := by
  rw [field,if_pos (by omega),show (i:Int).toNat=i by omega,List.getElem?_eq_getElem h]
  rfl

theorem top (w : Word) : Fast.Top (field w) w.length header := by
  intro i
  rw [field,if_neg (by omega),show ((w.length:Int)+↑i-↑w.length).toNat=i by omega]

theorem read (w : Word) (i : Nat) :
    (field w i)=((w++program)[i]?).getD false := by
  by_cases h : i<w.length
  · rw [input _ _ h,List.getElem?_append_left h,List.getElem?_eq_getElem h]
    rfl
  rw [List.getElem?_append_right (by omega),field,if_neg (by omega),
    show ((i:Int)-↑w.length).toNat=i-w.length by omega]
  by_cases u : i-w.length<program.length
  · have a : ∀k : Fin program.length,header.testBit k.val=(program[k.val]?).getD false :=
      by decide +kernel
    exact a ⟨_,u⟩
  rw [List.getElem?_eq_none (by omega),Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (by decide : header<2^21)
      (Nat.pow_le_pow_right (by decide : 0<2) (by rw [fixedLength] at u;omega)))]
  rfl

theorem blank (w : Word) (i : Int) (h : ↑w.length+21≤i) : field w i=false := by
  rw [field,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : header<2^21)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega)))

theorem loadedField (w : Word) :
    ∀i≥↑w.length,Ruler.frame (field w) 256 i=field w i := by
  have h := (top w).returns (k:=0) (P:=256) (by rw [beats])
  simpa using h

end Rule30.ForwardLoom.Bobbin.Port
