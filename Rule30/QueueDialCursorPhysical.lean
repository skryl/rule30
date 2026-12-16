import Rule30.QueueDialCursorPath

/-! The front comparisons stay between the current cursors. Calibration starts from the literal header length and the actual tick-one row. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
open Gong (release)
local notation "unitClock" => Portico.unit
variable (q : Clock)

theorem span (j : Nat) (b : Bool) (v : Word) :
    let r := q.tap (j+3*(b::v).length)
    let h := q.tap j
    let i := q.tap (atFour j b)
    let k := q.tap (atSix j b)
    r≤i ∧ i<h ∧ r≤k ∧ k<h ∧ i≠k := by
  have g := q.decreasing (show j<j+2 by omega)
  have u : q.tap (j+3)<q.tap (j+2) := q.decrease (j+2)
  have l : q.tap (j+3*(b::v).length) ≤ q.tap (j+3) := by
    cases v
    · simp
    exact Int.le_of_lt (q.decreasing (by simp;omega))
  cases b <;> simp only [atFour,atSix,if_true,if_false,Bool.false_eq_true] <;> omega

theorem extensionGap (j : Nat) :
    q.tap (j+3)≤q.tap j-3 := by
  have := q.decrease j
  have v : q.tap (j+2)<q.tap (j+1) := q.decrease (j+1)
  have u : q.tap (j+3)<q.tap (j+2) := q.decrease (j+2)
  omega

variable (p : CTS.Program) (w : Word)

def initial := w.length+(data p).length
def root := frame ((Bearing.code p).row w) 1

theorem starts : Bearing.level p w=initial p w+1 := by
  rw [Bearing.level,Flare.Focus.orderOf,TrackOrigin.tag,List.length_cons,List.length_append,
    initial];omega

theorem literal : root p w=(unitClock p w).x := by
  rw [root,Bearing.encoded];rfl

theorem ordinary (t : Nat) :
    frame (root p w) t=frame ((Bearing.code p).row w) (1+t) := by
  rw [root,Ruler.add]

theorem physical (live : ∀i,flow p w i≠[]) (n t : Nat) (h r : Int) :
    let j := initial p w+3*n
    let q := unitClock p w
    path p (Portico.cap p w) (root p w) (initial p w) w n t h r ↔
      t=Gong.age p (Bearing.level p w) w n ∧ h=q.tap j ∧ r=q.tap (j+3*(flow p w n).length) := by
  rw [literal,starts,←age];exact route p (unitClock p w) _ _ rfl live ..

theorem result (live : ∀i,flow p w i≠[]) (n : Nat) :
    report p (Portico.cap p w) (root p w) (initial p w) w n ↔
    (flow p w n).head?=some true := by
  rw [literal];exact hears p (unitClock p w) _ _ rfl live _

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Cursor
