import Rule30.DoubleTapePentRadixSevenTrio

/-! The first three accepted digits determine the append decision.
Changing this decision alone selects the short or long result. The
last three contacts feed three independent cells into the same
stationary return. None of these writes needs a changed command. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first second third shift replace)
open Three (Pin word)
open Fir (view)
open Recurrent (frame)
open Ivy.Fifo (Word)

def Branch (x : Row) (v : Word) (y : Row) (i : Value) :=
  Pin x 2354 (outputTape v y) (enable v) i

def edited (x : Row) (a b c : Bool) :=
  run (transfer (run x 60474) 4190 a b c) 1326
def switched (x : Row) (t : Bool) := replace (run x 64452) 2354 t
def saved (x : Row) (a b c : Bool) :=
  run (transfer (run x 65778) 1742 a b c) 1107
def Pins (x : Row) (i : Value) (t : Bool) (j : Value) :=
  run x 60474 4190=first i ∧ run x 61800 3578=second i ∧ run x 63126 2966=third i ∧
  run x 64452 2354=t ∧
  run x 65778 1742=first j ∧ run x 67104 1130=second j ∧ run x 68430 518=third j

variable {x y : Row} {i : Value} {v : Word}

theorem Round.input (g : Round x i v y) :
    Trio (run x 60474) 4190 (branchTape v y) i := by
  have z := Station.Round.arrival g
  let s := stage carryCode (stage carryCode (branchTape v y))
  have h := Held.step (a:=enterCode) (y:=Toggle.gate s) z
  change Held _ _ (apply enterCode (entering i)) at h
  rw [enter_cost,enter_act] at h
  have e : frame (view (run x 59241) 4752) 84=view (run x 60333) 4248 := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rw [e] at h
  have a := Pin.enter (y:=s) (o:=first) (i:=i) h
  rwa [←run_add] at a

theorem Round.accept (g : Round x i v y) (a b c : Bool) :
    Branch (Seven.edited x a b c) v y (word i a b c) :=
  Released.send (k:=enableCode v) (y:=outputTape v y) (g.input.write a b c)
    (enable_cost v) (enable v) _ (enable_act v _)

theorem Round.branch (g : Round x i v y) : Branch (run x 64452) v y i := by
  have h := Released.send (k:=enableCode v) (y:=outputTape v y) g.input.release
    (enable_cost v) (enable v) _ (enable_act v _)
  rwa [←run_add,←run_add] at h

theorem Branch.select (g : Branch x v y i) (t : Bool) :
    Trio (hop x 2354 t) 1742 (close y) (result v i t) := by
  have z : Released (replace x 2354 t) 2354 (outputTape v y) (shift i t) := g.taken t
  have a := Released.send (k:=mergeCode (Queue.input v))
    (y:=stage carryCode (stage carryCode (close y))) z
    (merge_cost _) first _ (merge_act (Queue.input v) (shift i t))
  rwa [assembled] at a

theorem Branch.output (g : Branch x v y i) :
    Trio (run x 1326) 1742 (close y) (update v i) := by
  have a := g.select (enable v i)
  rwa [hop,g.same,update_eq] at a

theorem Branch.commit (g : Branch x v y i) (t : Bool) :
    Packet (run (replace x 2354 t) 5085) y (result v i t) := by
  have a := Released.close (g.select t).release
  rwa [hop,←run_add,←run_add] at a

theorem Branch.returns (g : Branch x v y i) : Packet (run x 5085) y (update v i) := by
  have a := g.commit (enable v i)
  rwa [g.same,update_eq] at a

theorem Round.changeInput (g : Round x i v y) (a b c : Bool) :
    Packet (run (edited x a b c) 5085) y (update v (word i a b c)) :=
  (g.accept a b c).returns

theorem Round.changeBranch (g : Round x i v y) (t : Bool) :
    Packet (run (switched x t) 5085) y (result v i t) :=
  g.branch.commit t

theorem Round.output (g : Round x i v y) :
    Trio (run x 65778) 1742 (close y) (update v i) := by
  have a := g.branch.output
  rwa [←run_add] at a

theorem Round.changeOutput (g : Round x i v y) (a b c : Bool) :
    Packet (saved x a b c) y (word (update v i) a b c) :=
  Released.close (g.output.write a b c)

theorem Round.seven (g : Round x i v y) : Pins x i (enable v i) (update v i) := by
  have a := g.input.pins
  have b := g.output.pins
  rw [Display,←run_add,←run_add] at a b
  exact ⟨a.1,a.2.1,a.2.2,g.branch.value,b⟩

theorem Round.fullyEdited (g : Round x i v y) (a b c t d e f : Bool) :
    let q := edited x a b c
    let r := hop q 2354 t
    q 2354=enable v (word i a b c) ∧
    r 1742=first (result v (word i a b c) t) ∧
    hop r 1742 d 1130=second (result v (word i a b c) t) ∧
    pairRow r 1742 d e 518=third (result v (word i a b c) t) ∧
    Packet (run (transfer r 1742 d e f) 1107) y (word (result v (word i a b c) t) d e f) := by
  have h := g.accept a b c
  have w := h.select t
  exact ⟨h.value,w.value,(w.tail d e).1,(w.tail d e).2,Released.close (w.write d e f)⟩

end Rule30.HiddenTile.Holly.Home.Radix.Seven
