import Rule30.BobbinLogicTailMirrorCarryRibbonLinear
import Rule30.BobbinLogicTailMirrorCarryRibbonBoot

/-! The single low bit chooses an arbitrary substitution sequence and
its continuation. Both may depend on that bit, neither on the stored
binary word. All commands share one installed copy of the operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends convert realizes)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 1000000

def control (p : Tape) (s : State) := convert ([0,0]++p) (0::(p++[s.write])) s.ones
def launch (w : Word) (p : Tape) (s : State) :=
  State.mk 0 (tape w++control p s)

theorem automatic {p u : Tape} {w : Word} (h : Sends p (tape w) p u) (s : State) :
    turns (launch w p s) (2+p.length)=pre u s := by
  have a := (Boot.idle w).thenRun h
  have d : Sends ([0,0]++p) (control p s) (0::(p++[s.write])) s.ones :=
    realizes _ _ _ (by simp [Nat.add_comm,Nat.add_assoc])
  have y := a.join d
  have e := Fifo.Scale.closes (p:=0) (q:=s.write)
    (a:=tape w++control p s) (i:=[0,0]++p)
    (by rw [y.1];rfl)
  rw [List.length_append,y.2] at e
  exact e

def program (w : Word) (b : Bool) (f : Bool → List Op) (g : Bool → State) :=
  word ⟨0,b⟩ [.literal w,.write (fun i => control ((f i).flatMap clock) (g i))] (fun _ => 0)

def time (v : List Op) := 10+(2+(v.flatMap clock).length)
def result (w : Word) (v : List Op) (s : State) := pre (tape (run v w)) s

theorem execute (w : Word) (b : Bool) (f : Bool → List Op) (g : Bool → State) :
    turns (scan 0 (program w b f g)) (time (f b))=result w (f b) (g b) := by
  have a : turns (scan 0 (program w b f g)) 10=
      launch w ((f b).flatMap clock) (g b) := by
    rw [←Fifo.exact]
    unfold program
    have e := observed ⟨0,b⟩
      [.literal w,.write (fun i => control ((f i).flatMap clock) (g i))] (fun _ => 0)
    simpa only [last,launch,List.flatMap_cons,List.flatMap_nil,get,List.append_nil,
      show ones 0=[] by rfl,List.nil_append] using e
  rw [time,turns.add,a]
  exact automatic (perform _ _) _

theorem binary (w : Word) (b : Bool) (f : Bool → List Op) (g : Bool → State) :
    let x := program w b f g
    read x (stamp x (time (f b)))=result w (f b) (g b) := by
  dsimp only
  rw [Fifo.exact,execute]

theorem halt (w : Word) (b : Bool) (f : Bool → List Op) (g : Bool → State) :
    (∃t,line source (program w b f g) t=[]) ↔ drains (result w (f b) (g b)) := by
  rw [Fifo.halt,Depth.drop _ (time (f b)),execute]

theorem weighted (w : Word) (s : State) :
    turns (launch (bundle w) divider s) 80=pre (Ports.zeros (sum w)) s := by
  exact automatic (grouped w) s

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Ribbon.Scale
