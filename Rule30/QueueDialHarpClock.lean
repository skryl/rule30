import Rule30.QueueDialHarpLoop

/-! Use the first admission as the time origin. The sender is block 2, exactly 86 ticks later. The next stage begins at block 11. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

def sample (x : Row) (d : Bool) := Quint.change (run x 86) d (-37)
def next (x : Row) (d : Bool) : Row := fun i => run (sample x d) 343 (i-198)

theorem notChanged (x : Row) : next x false=stepBy x 11 := by
  funext i
  change run (run x 86) 343 (i-198)=run x 429 (i-198)
  rw [←run_add]

theorem meter (x : Row) (t : Nat) (i : Int) :
    run (output x) t i=run (Recurrent.turn x) (78+t) (i-36) := by
  change run (fun j => run x 91 (j-42)) t i=
    run (fun j => run x 13 (j-6)) (78+t) (i-36)
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add]
  congr 1 <;> omega

theorem written (x : Row) (d : Bool) :
    write (output x) d=fun i => sample (Recurrent.turn x) d (i-36) := by
  funext i
  cases d
  · exact meter x 8 i
  change Recurrent.toggle (run (output x) 8) (-1) i=
    Recurrent.toggle (run (Recurrent.turn x) 86) (-37) (i-36)
  rw [Recurrent.toggle,Recurrent.toggle,meter]
  split <;> split <;> first | rfl | omega

theorem movement (x : Row) (d : Bool) :
    Recurrent.turn (resumeStage x d)=next (Recurrent.turn x) d := by
  funext i
  change run (fun j => run (fun l => run (fun k => run (write (output x) d) 5
    (k-6)) 26 (l-12)) 299 (j-138)) 13 (i-6)=run (sample (Recurrent.turn x) d) 343 (i-198)
  rw [written,Recurrent.translate,←run_add,Recurrent.translate,←run_add,
    Recurrent.translate,←run_add,Recurrent.translate]
  congr 1 <;> omega

theorem intake (h : Ready x y a b) :
    let z := Recurrent.turn x
    z (-1)=a ∧ z 2=(!(a ^^ b)) ∧ run z 8 (-1)=(a && !b) ∧
    run z 7 0=(!(a && !b)) := by
  have p := Seesaw.compare (a:=a) (b:=a ^^ b) h
  have z : (a && (a ^^ b))=(a && !b) := (by decide : ∀u v:Bool,(u && (u ^^ v))=(u && !v)) a b
  rw [z] at p
  dsimp only
  change run x 13 (-7)=a ∧ run x 13 (-4)=(!(a ^^ b)) ∧
    run (fun i => run x 13 (i-6)) 8 (-1)=(a && !b) ∧
    run (fun i => run x 13 (i-6)) 7 0=(!(a && !b))
  rw [Recurrent.translate,←run_add,Recurrent.translate,←run_add]
  exact p

theorem delivery (h : Ready x y a b) :
    run (Recurrent.turn x) 86 (-37)=a ∧ run (Recurrent.turn x) 85 (-36)=(!a) := by
  have p := emitted (begin h)
  rw [meter,meter] at p
  exact p

end Rule30.Penta.Dial.Harp
