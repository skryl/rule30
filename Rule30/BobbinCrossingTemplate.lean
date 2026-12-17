import Rule30.BobbinReachResult

/-! Two input cells, one rank-four clock tap and one fixed three-cell test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Crossing
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Pin (rate top pattern header input live elapsed time returnDate)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {x y : Row} {w : Word} {a b : Bool} {i j k m n p r s t : Nat}

def pin : Int := -18
def bits (a b : Bool) := 215769620009+16*(!a).toNat+64*b.toNat
def result (a b : Bool) := walk (bits a b) 154

theorem operands (a b : Bool) :
    bits a b >>> 18=823095 ∧
    (bits a b).testBit 4=(!a) ∧ (bits a b).testBit 6=b ∧
    bits a b >>> 7=bits true true >>> 7 := by
  cases a <;> cases b <;> decide +kernel

theorem literals (a b : Bool) (j : Fin 7) (l : j.val≠4) (u : j.val≠6) :
    (bits a b).testBit j.val=(bits true true).testBit j.val := by
  decide +revert +kernel

theorem continuation (a b : Bool) :
    walk (bits a b) 4096=(bits a b ^^^ 1) := by
  cases a <;> cases b <;> decide +kernel

theorem output (a b : Bool) :
    (result a b).testBit 0=(a && b) ∧ (result a b).testBit 1=true ∧
    (result a b).testBit 2=true := by
  cases a <;> cases b <;> decide +kernel

theorem packet :
    ∀ j : Fin 11,(result true true).testBit (1+j.val)=(619:Nat).testBit j.val := by
  decide +kernel

theorem precursor : walk 788609 102=823095 := by decide +kernel

theorem past (a b : Bool) (j : Fin 38) (l : 0<j.val) :
    let v := walk (bits a b) (154-j.val)
    ¬(v.testBit j.val=false ∧ v.testBit (j.val+1)=true ∧ v.testBit (j.val+2)=true) := by
  decide +revert +kernel

theorem returnBit (b : Bool) :
    (walk (bits true b) (154+rate*Pin.reduced b)).testBit 0=b := by
  cases b <;> decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Crossing
