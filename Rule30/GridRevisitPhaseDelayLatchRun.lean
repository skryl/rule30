import Rule30.GridRevisitPhaseDelayLatchTape
import Rule30.GridRevisitPhaseDelayLatchWindow
import Rule30.GridRevisitPhaseWheelHold
import Rule30.HiddenFollowPathStation

/-!
The first high query selects a literal memory bit. Its 34-tick delay
is copied to one physical cell every two plates. Testing a single-site
intervention at any report also tests all later reports.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
open HiddenFollow HiddenFollow.Phase
open Pair (Bits)
open Ruler (frame)
open HiddenTile.Relay (put)
open HiddenTile.Fir (view view_run)

def row (f w : Bits) := load 0 (Wheel.Hold.idle 0 24) f w
def time (k : Nat) := 4025+2388*k
def ray (k : Nat) : Int := -232-519-↑(time k)
def tick (k n : Nat) := time k+1776*n
def site (n : Nat) : Int := -216-612*↑n

variable {f w : Bits} {k : Nat}

theorem board (f w : Bits) : Board (row f w) 0 f w := loaded _ _ _ _
theorem tape (f w : Bits) : Tap.Supply (row f w) 0 24 :=
  fun n => ((Wheel.Hold.ready 0 24) n).congr (fun r l => (west _ _ _ _ r l).symm)

theorem start (h : First f k) (w : Bits) :
    Window (frame (row f w) (time k)) (ray k) (w k) := by
  have r := read (board f w) h
  obtain ⟨u,c⟩ := ((tape f w).wait r.1 r.2.2).step r.2.1
  have e := (window (w k) u c).repeat (k+1)
  simp only [←Ruler.add,show span true=1194 by rfl,show State.low.cost true=883 by rfl] at e
  rwa [show arrival k (w k)+883+early (w k)+1776*(k+1)=time k by
         unfold time arrival early;cases w k <;> simp <;> omega,
       show 0-↑(1194:Nat)-1194-2388*↑(k+1:Nat)=ray k by unfold ray time;omega] at e

theorem visit (h : First f k) (w : Bits) (n : Nat) :
    Window (frame (row f w) (tick k n)) (ray k-2388*↑n) (w k) := by
  rw [tick,Ruler.add]
  exact (start h w).repeat n

theorem copy (h : First f k) (w : Bits) (n : Nat) :
    run (row f w) (tick k n) (site n)=w k := by
  have e := (visit h w n).raw
  rwa [frame,show ray k-2388*↑n+535+↑(tick k n)=site n by unfold ray tick site;omega] at e

theorem edited (x : Row) (t : Nat) (i : Int) (b : Bool) :
    put (frame x t) i b=view (put (run x t) (i+↑t) b) t := by
  funext r
  simp [put,frame,view,Int.add_comm]

theorem clear (h : First f k) (w : Bits) (n m : Nat) :
    run (put (run (row f w) (tick k n)) (site n) false) (1776*(m+1)) (site (n+(m+1)))=false := by
  have e := (((visit h w n).reset).repeat m).raw
  rw [←Ruler.add,frame,edited,view_run,view,
    show ray k-2388*↑n+535+↑(tick k n)=site n by unfold ray tick site;omega] at e
  rwa [show ↑(tick k n)+(ray k-2388*↑n-2388-2388*↑m+535+↑(1776+1776*m:Nat))=
         site (n+(m+1)) by unfold ray tick site;omega,show 1776+1776*m=1776*(m+1) by omega] at e

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
