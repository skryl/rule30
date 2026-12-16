import Rule30.MarchSpool

namespace Rule30.MovingReel.March.Spool
open Drive (Command Program boot finite)
open Fifo (Gates stream slot first pair front script seed)
open Center.Reverse (word)
open ForwardLoom.Braid (view)
open QueueVeto.FuseLine (First pulse)
open Rotor.Front.Pair.Compass.Queue.Flare (bit)
open Vault (ear report release stored target Route)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {p : Program} {z : Row} {a b s : Bool} {i n k : Nat} {f : Gates}

theorem openRead (h : Cache.At p z i 24 (Fifo.pair a b)) (e : p i=some first) :
    Vault.At z p (i+1) (bare a) := by
  have v := Fifo.applyStep h e (Fifo.firstOK ..)
  refine ⟨v.west,?_⟩
  rw [←cropped _ _ 13 24 (by decide),v.data]
  cases a <;> cases b <;> decide +kernel

theorem receive (h : Vault.At z p i (bare a)) (e : p i=some (adapt s)) :
    Vault.At z p (i+1) (stored (a ^^ s)) := h.go e (transfer a s)

theorem pin (h : Vault.At z p i (bare a)) : Fifo.lane z i=a := by
  have g := Center.word_bit (station z i) 0 (show 12<13 by decide)
  rw [h.2,show (bare a).testBit 12=a by cases a <;> decide +kernel] at g
  simpa [Fifo.lane,station,view] using g.symm

theorem ship (h : Vault.At z p i (bare a)) (e : p i=some (adapt s))
    (g : p (i+1)=some release) :
    Vault.At z p (i+2) (target (a ^^ s)) :=
  (receive h e).go g (Vault.deliver _)

end Rule30.MovingReel.March.Spool
