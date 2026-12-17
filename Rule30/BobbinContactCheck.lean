import Rule30.BobbinContactTemplate

/-! Exact finite certificates for the raw write, read and alarm computations. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Contact
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (alarm reports pin)
open Echo (front)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {a b c d : Bool} {w : Word} {i j k m n p s t : Nat}

def Good (a b : Bool) :=
  Echo.Valid (bits a b) 24 ∧
    Echo.Match (bits a b) 24 312738048 (part a b) ∧
    Echo.Match (bits a b) 24 8388608 (bits a b ^^^ a.toNat) ∧
    Echo.sample (bits a b) 24 write 0=(!(a && b)) ∧
    Echo.sample (bits a b) 24 read 0=(!(a && b))

instance (a b : Bool) : Decidable (Good a b) := by unfold Good;infer_instance

theorem anchor :
    Echo.Match Echo.band 24 (19*16777216-312738048) (bits true true) := by decide +kernel

theorem chart (a b : Bool) : Good a b := by
  cases a <;> cases b <;> decide +kernel

theorem recorded (a b : Bool) :
    (walk (bits a b) write).testBit 0=(!(a && b)) ∧
    (walk (bits a b) read).testBit 0=(!(a && b)) := by
  obtain ⟨v,_,_,e,f⟩ := chart a b
  exact ⟨(Echo.evaluate v _ _ (by decide)).trans e,(Echo.evaluate v _ _ (by decide)).trans f⟩

theorem half (a b : Bool) :
    walk (bits a b) 8388608=(bits a b ^^^ a.toNat) :=
  Echo.verified (chart a b).1 (chart a b).2.2.1

theorem prepared (n : Nat) (a b : Bool) : walk (bits a b) (ready n)=part a b := by
  obtain ⟨v,e,_⟩ := chart a b
  apply Echo.verified v
  rw [(timing n).1]
  refine ⟨e.1,fun j => ?_⟩
  rw [Echo.sample,show (312738048+16777216*n)%2^24=312738048%2^24 by omega]
  exact e.2 j

end Rule30.ForwardLoom.Bobbin.Fifo.Contact
