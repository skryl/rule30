import Rule30.HiddenTileWillowEnd

/-! After a list of jobs, the terminal input is the Boolean test of
the two live slots. The same stationary tests apply at every length. -/
namespace Rule30.HiddenTile.Willow
open Fir (view)
open Two.Feedback.Five (packet)

def loss (n : Nat) := 192*n+61
def finish (n : Nat) := 416*n+13100
def centered (x : Row) (n : Nat) := view x (-↑(loss n))
def Loaded (x : Row) (i : Slot) (qs : List Job) (p : Test) := On x i qs (terminal p)
def start (qs : List Job) (i : Slot) (p : Test) : Row := fun j =>
  if j<0 then rack qs (terminal p) j else (packet (encode i)).testBit j.toNat
def Recorded (r : Nat → Row) (n : Nat) (b : Bool) :=
  Elm.reports r b ∧ (b=true → Elm.First r (finish n))

variable {x : Row} {i : Slot} {qs : List Job} {p : Test}

theorem initial (qs : List Job) (i : Slot) (p : Test) :
    Loaded (start qs i p) i qs p := by
  refine ⟨fun j h => ?_,fun j h => ?_⟩
  · rw [start,if_pos h]
  simp [start,show ¬(↑j:Int)<0 by omega]

theorem Loaded.last (g : Loaded x i qs p) :
    Final (atTurn x qs.length) (eval qs i) p := On.done g

theorem presentation (x : Row) (n : Nat) :
    view (run (dock (atTurn x n)) 12965) (-8695)=
      view (run (centered x n) (finish n)) (-8695) := by
  rw [dock,atTurn.actual,centered,Fir.view_run,←run_add,Fir.view_run,
    Fir.view_run,←run_add]
  funext j
  simp only [view,loss,finish]
  congr 1
  omega

theorem Loaded.output (g : Loaded x i qs p) :
    Elm.Output (run (centered x qs.length)) (finish qs.length) (p (eval qs i)) := by
  rw [Elm.Output,←presentation]
  exact g.last.launch

theorem record {r : Nat → Row} {n : Nat} {b : Bool} (g : Elm.Station r (finish n) b) :
    Recorded (Elm.look r (finish n)) n b :=
  ⟨⟨g.breaks (by unfold finish;omega),g.detect,
    fun h => (h ▸ g : Elm.Station r (finish n) false).cold⟩,
    fun h => (h ▸ g : Elm.Station r (finish n) true).first⟩

end Rule30.HiddenTile.Willow
