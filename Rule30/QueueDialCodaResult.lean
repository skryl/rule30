import Rule30.QueueDialCodaDecision
import Rule30.QueueDialTintResult

/-! Apply the finite test to Tint. A proposed fixed-source alarm
using only an effectively chosen finite reader and start offset
would supply an effective Boolean test for CM2 termination. The
undecidability theorem is external to this reduction. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

open Pulse (Word)

def tint (p : CTS.Program) (w : Word) : Feed (Option Tint.Packet) 3 where
  stream := Tint.output p w
  base := Tint.power p w 0
  positive := Tint.positive ..
  phase i := ⟨i%3,by omega⟩
  spin i := i+1
  spins i := Fin.ext (Nat.mod_add_mod _ _ _).symm
  mark i b := some (i.val,b)
  blank := none
  dark s h := Tint.blank p w s (.inr (by rwa [Tint.base]))
  lit i d := Tint.received p w _ i d (by rw [Tint.scaled p w i])

theorem tintAlarm (p : CTS.Program) (w : Word) {n : Nat}
    (D : Reader (Option Tint.Packet) n) (start : Nat) :
    check (tint p w) D start=true ↔
      ∃s,start≤s ∧ D.alarm (now (tint p w) D start s).1=true :=
  captured ..

structure Instance (α : Type) where
  colors : Nat
  states : Nat
  feed : Feed α colors
  reader : Reader α states
  start : Nat

variable {α : Type}

def signal (x : Instance α) := fires x.feed x.reader x.start
def answer (x : Instance α) := check x.feed x.reader x.start

theorem reduction (setup : Two.CM.Table → Two.CM.State → Instance α)
    (ok : ∀p s,signal (setup p s) ↔ Two.CM.Terminates p s)
    (p : Two.CM.Table) (s : Two.CM.State) :
    answer (setup p s)=true ↔ Two.CM.Terminates p s :=
  (captured ..).trans (ok p s)

structure Gate where
  states : Nat
  reader : Reader (Option Tint.Packet) states
  start : Nat

def fixed (G : Two.CM.Table → Two.CM.State → Gate)
    (p : Two.CM.Table) (s : Two.CM.State) : Instance (Option Tint.Packet) :=
  ⟨3,(G p s).states,tint Penta.Fixed.source (Penta.CM.input p s),(G p s).reader,(G p s).start⟩

theorem fixedReduction (G : Two.CM.Table → Two.CM.State → Gate)
    (ok : ∀p s,signal (fixed G p s) ↔ Tint.fires Penta.Fixed.source (Penta.CM.input p s))
    (p : Two.CM.Table) (s : Two.CM.State) :
    answer (fixed G p s)=true ↔ Two.CM.Terminates p s :=
  reduction (fixed G) (fun p s => (ok p s).trans (Tint.fixed p s)) p s

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Coda
