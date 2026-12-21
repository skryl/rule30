import Rule30.LampStopCarrier29RimQuarterDuetBridgeClean
import Rule30.LampStopCarrier29RimQuarterDuetBridgePrefix

/-! Delay a wildcard handoff through any previously known trit
history. The bounded cone variant needs only a common interval on the
initial row. The first unknown eastern site lies exactly one cell beyond
that interval. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Line
open Rearm (West preload)

def terminal (s : RingScan.Tape) := line scrub (receiver s)
def record (x : Row) (n t : Nat) := (List.range t).map (trit x n)
def window (x y : Row) (n t : Nat) :=
  ∀i : Int,1-↑n≤i → i≤2*↑t-↑n → x i=y i
def place (x y : Row) (n t : Nat) (s : RingScan.Tape) :=
  complete y n (preload (record x n t) (terminal s))

variable {x y : Row} {n t : Nat} {s : RingScan.Tape} {v : Trace}

theorem known (m : 2≤n) (a : Shows x n v) (h : West x n=preload v (terminal s)) :
    Pair.Signal (frame x (v.length+279)) (n+438) 0 0 (some (frame x v.length (1-↑n))) ∧
    West (frame x (v.length+279)) (n+438)=s := by
  rw [Ruler.add]
  exact flag (Rearm.release m a h)

theorem chronology (e : window x y n t) : Shows y n (record x n t) := by
  intro i l
  have p : i<t := by simpa [record] using l
  have f (j : Int) (a : 1-↑n≤j) (b : j≤2-↑n) : frame x i j=frame y i j :=
    light_cone (fun k g h => e k (by omega) (by omega))
  simp only [record,List.getElem_map,List.getElem_range,Quad.Pulse.Beat.Toggle.trit]
  rw [f _ (by omega) (by omega),f _ (by omega) (by omega)]

theorem common (e : window x y n t) : record x n t=record y n t := by
  apply List.ext_getElem
  · simp [record]
  intro i l r
  have f := chronology e i l
  rw [←f]
  simp only [record,List.getElem_map,List.getElem_range]

theorem cut (x y : Row) (n t : Nat) (s : RingScan.Tape) (i : Int) (l : 1-↑n≤i) :
    place x y n t s i=y i := by rw [place,complete,if_neg (by omega)]

theorem bounded (m : 2≤n) (e : window x y n t) (s : RingScan.Tape) :
    let z := frame (place x y n t s) (t+279)
    Pair.Signal z (n+438) 0 0 (some (run y t (1-↑n+↑t))) ∧ West z (n+438)=s := by
  have l : window x (place x y n t s) n t := by
    intro i a b
    rw [cut _ _ _ _ _ _ a]
    exact e i a b
  have f := known (s:=s) m (chronology l) (completed _ _ _)
  rw [show (record x n t).length=t by simp [record],
    Ruler.same (cut x y n t s) t (1-↑n) (by omega)] at f
  exact f

end Adjust.Quarter.Duet.Bridge.Line
end Rule30.LampStop.Carrier29.Rim
