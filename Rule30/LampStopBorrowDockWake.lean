import Rule30.LampStopBorrowDockBoard
import Rule30.GridRevisitPhaseForkWakeSubtractStream

/-!
A delayed physical command, a serial program and the stationary
detector on one ordinary orbit. The request index is part of the
schedule. The operand and receiver region is shared by both commands.
-/
namespace Rule30.LampStop.Borrow.Landing.Wake
open Grid.Revisit.PhaseCounter
open Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay
open HiddenTile.Register (detector)
open HiddenTile.Restart (Past)
open HiddenTile.Relay (put)
open Script (Job ticks code value)
open Diagonal.Packets (readAt)

def due (k : Nat) (v : List Job) := Stream.date k+ticks v+1
def input (k : Nat) (v : List Job) := wire (due k v) (code v)
def board (k : Nat) (g : Bool) (v : List Job) :=
  Stream.load (origin (due k v)) k (input k v) g
def site (k : Nat) (v : List Job) := origin (due k v)-↑(Stream.date k)

theorem same (k : Nat) (g b : Bool) (v : List Job) (i : Int)
    (l : i<origin (due k v)-2*↑(Stream.date k)) : board k g v i=board k b v i := by
  simp only [board,Stream.load,Stream.native,Stream.offset]
  rw [if_pos (by omega),if_pos (by omega)]

theorem entered (k : Nat) (g : Bool) (v : List Job) :
    Plan (run (board k g v) (Stream.date k)) (site k v) g v (due k v) := by
  obtain ⟨a,b⟩ := Stream.read (origin (due k v)) k (input k v) g
  constructor
  · funext n
    rw [site,show origin (due k v)-↑(Stream.date k)-1=
      origin (due k v)-1-↑(Stream.date k) by omega,later]
    exact a n
  rw [site,show origin (due k v)-↑(Stream.date k)+1=
    origin (due k v)+1-↑(Stream.date k) by omega,later,Nat.add_zero]
  exact b

theorem ready (k : Nat) (g : Bool) (v : List Job) :
    Boundary (board k g v) (due k v) (due k v) (value g v) := by
  obtain ⟨a,b⟩ := Stream.read (origin (due k v)) k (input k v) g
  exact end_state a b rfl rfl

theorem west (k : Nat) (g : Bool) (v : List Job) :
    Past (board k g v) (limit (due k v) (due k v)) :=
  (ready k g v).past

theorem alarm (k : Nat) (g : Bool) (v : List Job) (s : Nat) :
    detector.fires (run (board k g v) s) ↔ s=Dock.date (due k v) ∧ value g v=true :=
  (ready k g v).detect (k:=0) rfl s

theorem edit (k : Nat) (g b : Bool) (u v : List Job) (s : Nat) :
    let t := Stream.date k+ticks u
    let i := site k (u++v)-↑(ticks u)
    let y := run (board k g (u++v)) t
    y (i+1)=value g u ∧ (detector.fires (run (put y (i+1) b) s) ↔
      s+t=Dock.date (due k (u++v)) ∧ value b v=true) := by
  have a := (entered k g (u++v)).cut
  dsimp only
  rw [run_add]
  exact ⟨a.regular.state,(a.write b).detect (by
    unfold site origin due;rw [Script.ticks_append];omega)
    (by unfold due;rw [Script.ticks_append];omega) s⟩

end Rule30.LampStop.Borrow.Landing.Wake
