import Rule30.QueueDialQuintClock

/-! Absolute coordinates for the ordinary readings and one diagnostic bit flip. Every later reading in the opposite parity class remains unchanged. -/
namespace Rule30.Penta.Dial.Quint
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}

def clock (j : Nat) := 234*j+11
def site (j : Nat) : Int := -1-108*↑j
def read (x : Row) (j : Nat) := run x (clock j) (site j)
def flip (x : Row) (j : Nat) := Recurrent.toggle (run x (clock j)) (site j)
def replay (x : Row) (j k : Nat) := run (flip x j) (clock k-clock j) (site k)

theorem coordinate (x : Row) (j : Nat) (i : Int) :
    run (atStage x j) 11 i=run x (clock j) (i-108*↑j) := by
  unfold atStage stepBy Recurrent.frame
  rw [Recurrent.translate,←run_add,clock]
  congr 1 <;> omega

theorem pin (h : Ready x a b) (j : Nat) : read x j=pick a b j :=
  (coordinate x j (-1)).symm.trans (route h j).1

theorem afterFlip (x : Row) (j : Nat) :
    write (atStage x j)=fun i => flip x j (i-108*↑j) := by
  funext i
  rw [write,flip,Recurrent.toggle,Recurrent.toggle,site,coordinate]
  split <;> split <;> first | rfl | omega

theorem relative (x : Row) (j t : Nat) :
    replay x j (j+1+t)=read (edited (atStage x j)) t := by
  unfold replay read edited alternative resume stepBy Recurrent.frame
  rw [afterFlip,Recurrent.translate,←run_add,Recurrent.translate,←run_add,
      Recurrent.translate,←run_add,Recurrent.translate]
  unfold clock site
  congr 1 <;> omega

theorem sensitivity (h : Ready x a b) (j k : Nat) (l : j<k) :
    replay x j k=(if j%2=k%2 then !read x k else read x k) := by
  let t := k-j-1
  have e : k=j+1+t := by unfold t;omega
  rw [e,relative,pin (route h j).2,pin h]
  unfold pick
  split <;> split <;> split <;> split <;> first | rfl | omega

end Rule30.Penta.Dial.Quint
