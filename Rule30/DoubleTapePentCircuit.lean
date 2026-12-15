import Rule30.DoubleTapePentDrive
import Rule30.TwoBarrington

/-!
Barrington programs on the stationary pentad. A single initial
site chooses the requested truth value. Subsequent commands are
read at the same physical pin, every 6201 ticks. Their values can
also be supplied one at a time on a common initial orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Circuit
open Rule30.Two
open Pulse.Five (Formula)
open Rule30.Two.Feedback
set_option Elab.async false

variable {α : Type}

def script (f : Formula α) := Barrington.compile f .b false
def bits (f : Formula α) (v : α → Bool) := (script f).map (Barrington.read v)
def request (b : Bool) : State := if b then 4 else 0
def date (f : Formula α) := 6201*(script f).length+6566

def install (f : Formula α) (v : α → Bool) (b : Bool) :=
  Report.word (Word.program (bits f v)) (script f).length (request b)

theorem length (f : Formula α) (v : α → Bool) :
    (bits f v).length=(script f).length := List.length_map _

theorem budget (f : Formula α) :
    (script f).length≤10*4^f.depth ∧
    (script f).length+3≤13*4^Barrington.rank f :=
  ⟨Barrington.depth_cost f .b false,Barrington.cost f .b false⟩

theorem evaluate (f : Formula α) (v : α → Bool) (b : Bool) :
    Five.eval (bits f v) (label (request b))=0 ↔ f.eval v=b := by
  change Barrington.runPins v (Barrington.compile f .b false) _=0 ↔ _
  rw [Barrington.correct,Bool.xor_false]
  cases b <;> cases f.eval v <;> decide

theorem query (f : Formula α) (v : α → Bool) (j : Int) :
    install f v false j≠install f v true j ↔ j= -2 := by
  rw [install,install,Report.word,Report.word]
  split
  · simp;omega
  exact Pent.single _ _

theorem ready (f : Formula α) (v : α → Bool) (b : Bool) :
    Stream.Patch (Word.program (bits f v)) (install f v b) (request b) (bits f v).length := by
  rw [length]
  exact Report.patch _ _ _

theorem pin (f : Formula α) (v : α → Bool) (b : Bool) (i : Nat) (l : i<(script f).length) :
    run (install f v b) (6201*i+533) (-249)=Barrington.read v (script f)[i] := by
  rw [Word.command (ready f v b) (show i<(bits f v).length by rw [length];exact l)]
  exact List.getElem_map _

theorem state (f : Formula α) (v : α → Bool) (b : Bool) (i : Nat)
    (l : i≤(script f).length) :
    label (read (run (install f v b) (6201*i)))=
      Barrington.runPins v ((script f).take i) (label (request b)) := by
  rw [Word.prefix_state (ready f v b) (show i≤(bits f v).length by rw [length];exact l)]
  rw [bits,←List.map_take];rfl

theorem substitute (f : Formula α) (u v : α → Bool) (b : Bool) (t : Nat) :
    Report.alarm.fires (Word.drive (bits f v) (install f u b) t) ↔
    t=date f ∧ f.eval v=b := by
  have a := Word.substitute (bits f u) (bits f v)
    ((length f u).trans (length f v).symm) (request b) t
  rw [length,length,evaluate] at a
  exact a

theorem pulse (f : Formula α) (v : α → Bool) (b : Bool) (t : Nat) :
    Report.alarm.fires (run (install f v b) t) ↔ t=date f ∧ f.eval v=b := by
  have r := Word.autonomous (bits f v) (request b) t
  rw [length] at r
  rw [←show Word.drive (bits f v) (install f v b) t=run (install f v b) t from r,substitute]

def encoder (f : Formula α) (v : List Bool → α → Bool) (b : Bool) :=
  Report.encoder (fun w => Word.program (bits f (v w))) (fun _ => (script f).length)
    (fun _ => request b)

theorem physical (f : Formula α) (v : List Bool → α → Bool) (b : Bool) (w : List Bool) :
    (encoder f v b).row w=install f (v w) b := Report.physical _ _ _ _

theorem geometry (f : Formula α) (v : List Bool → α → Bool) (b : Bool) (w : List Bool) :
    let t := date f+9696
    (encoder f v b).start w=Three.Report.End.cut t ∧
    ((encoder f v b).data w).length=Report.size t := by
  dsimp only [encoder,Report.encoder,Seal.encode,Report.erase,Report.time]
  rw [Word.clock,List.length_ofFn]
  exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Circuit
