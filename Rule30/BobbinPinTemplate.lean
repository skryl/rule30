import Rule30.BobbinSeamResult

/-! A 30-cell leading word. Its last two variable inputs preserve the raw rank-four tap. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def bits (a b : Bool) : Nat := 401538305+2*(!a).toNat+4*(!b).toNat

theorem continuation (a b : Bool) :
    walk (bits a b) 4096=(bits a b ^^^ 1) := by
  cases a <;> cases b <;> decide +kernel

theorem upperWord (a b : Bool) :
    bits a b >>> 9=784254 ∧ walk (bits a b) 1 >>> 9=788609 ∧
    (bits a b).testBit 0=true ∧ (bits a b).testBit 1=(!a) ∧ (bits a b).testBit 2=(!b) := by
  cases a <;> cases b <;> decide +kernel

theorem returnWord : walk 784254 256=784254 ∧ walk 788609 256=788609 ∧
    walk 788609 255=784254 := by decide +kernel

theorem tableWord : Queue.Fast.raw source=List.ofFn (fun j : Fin 21 => Nat.testBit 788609 j) := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
