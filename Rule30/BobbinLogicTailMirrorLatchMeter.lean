import Rule30.BobbinLogicTailMirrorLatchPrefix
import Rule30.BobbinLogicTailMirrorLatchDispatch

/-! One shared counter can control the remainder of the source.
A short terminal script transfers its value to the write phase.
The same script works at every count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends convert realizes)
open Release (higher timer)
set_option Elab.async false

def ready (u : Tape) := writeState 1 ⟨1,u⟩
def release (u : Tape) := (ready u).flatMap higher++[3,3]
def meter (u : Tape) := timer 2 (release u)
def phaseAt (n : Nat) (u : Tape) := State.mk (2+phase n) (1::u)

theorem armed (u : Tape) : send 4 (release u)=⟨1,ready u⟩ := by
  rw [release,send.append,Release.peel]
  change State.mk 1 (ready u++[])=_
  rw [List.append_nil]

theorem wake (n : Nat) (u : Tape) :
    turns ⟨4,register n++meter u⟩ 3=⟨1,register (n+1)++ready u⟩ := by
  have z : Over Payload [0] := by unfold Over;decide
  have e (k : Nat) : memory k [0]=register k := by simp [memory,tagAt,register]
  have g := (advance z n).1
  have t := triple g
  rw [(advance z n).2.1,e,e] at t
  rw [e] at g
  obtain ⟨p,v⟩ := Release.steadyAt g 2
  change turn (turns ⟨4,register n⟩ 2)=_ at t
  rw [turn,p,steady v] at t
  change turn (turns ⟨4,register n++timer 2 (release u)⟩ 2)=_
  rw [Release.held g]
  change send 4 (_++_)=_
  rw [send.append,steady v,t]
  exact congrArg (pre _) (armed u)

theorem transfer (n : Nat) (u : Tape) :
    turns ⟨4,register n++meter u⟩ 5=turn (phaseAt n u) := by
  change turns _ (3+2)=_
  rw [turns.add,wake]
  change turn (send 1 (register (n+1)++ready u))=_
  have g : send 1 (register (n+1))=⟨1,List.replicate (n+1) 3++[1]⟩ :=
    Release.first (d:=0) (.inl rfl) _
  rw [send.append,g]
  change turn (pre _ (send 1 (writeState 1 _)))=_
  rw [state]
  change send 1 ((List.replicate (n+1) 3++[1])++u)=_
  rw [List.append_assoc,Release.addAge,phase.add,
      show 1+(phase n+1)=2+phase n from (show ∀i : Digit,1+(i+1)=2+i by decide) _]
  rfl

def script (k : Nat) (u : Tape) := convert (pad k) (pad k) (meter u)
def machine (n : Nat) (t : Word) (u : Tape) :=
  Energy.literal 4 (board n t++script t.length u)

theorem compiled (n : Nat) (t : Word) (u : Tape) :
    turns (scan 0 (machine n t u)) (20*t.length)=
      ⟨4,register (total n t)++meter u⟩ := by
  have g := (complete n t).join (realizes (pad t.length) _ (meter u) rfl)
  rw [machine,Energy.install,script]
  exact (Spool.held g.1).trans (congrArg (State.mk 4) g.2)

theorem branch (n : Nat) (t : Word) (u : Tape) :
    (∃i,line source (machine n t u) i=[]) ↔ drains (phaseAt (total n t) u) := by
  rw [Fifo.halt,Depth.drop _ (20*t.length),compiled,Depth.drop _ 5,transfer]
  exact (Depth.drop _ 1).symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
