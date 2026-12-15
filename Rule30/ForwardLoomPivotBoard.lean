import Rule30.ForwardLoomPivotRate

/-! All diagonal inputs are frames of the same board, including
those with different numbers of prefix writes. Away from the
diagonal the same receiver opens on a different upper orbit. -/
namespace Rule30.ForwardLoom.Pivot
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word dark)
open Spark.Source (program)
open Ruler (frame)
open Cadence (Window station port miss shifted socket timing retained)

variable (n i : Nat) (u v : Word)

def baseRow := (mount n).physical (rate n*initial n i v)
def commonRow := (mount n).physical (rate n*cycle n)
def board := frame (baseRow n i v) (elapsed n i u)
def address := station (total n) (elapsed n i u)
def pin := port (total n) (elapsed n i u)
def report := miss (ticks n i u) (address n i u)
def extent := (mount n).width (Glass.right program)

theorem sameBoard (l : i≤n) :
    board n i u (tail n i i)=frame (commonRow n) (elapsed n i u) := by
  rw [board,baseRow,clicked n l];rfl

theorem gate : Spark.Gate (baseRow n i v) (total n) :=
  (mount n).opening _

theorem opening (h : u.length=span n i) (l : i≤n) :
    Window (board n i u v) (ticks n i u) (address n i u) :=
  shifted (gate n i v) (sum n h l) (multiple n i u)

theorem shape (h : u.length=span n i) (l : i≤n) :
    pin n i u+↑(elapsed n i u)=159+104*↑(total n) ∧
    report n i u+3*elapsed n i u=314+209*total n := by
  have g := sum n h l
  exact ⟨(socket (show elapsed n i u≤total n by omega) (multiple n i u)).trans
    (Spark.geometry _),timing g (multiple n i u)⟩

theorem actual (h : u.length=span n i) (l : i≤n) :
    run (board n i u v) (ticks n i u) (pin n i u)=value n i v := by
  have z : (mount n).t=(mount n).ref.P*(rate n*budget n) := by
    change total n=(panel n).P*_
    rw [dyadic,total,period,Nat.mul_assoc]
  have g := (mount n).contact (rate n*initial n i v) z
  rw [←Nat.mul_add] at g
  exact (retained (sum n h l) (multiple n i u) (baseRow n i v)).trans g

theorem blank (r : Int) (l : site 0+↑(extent n)≤r) : board n i u v r=false := by
  let q := site 0+↑(extent n)-1
  have g : ∀j>q,baseRow n i v j=false := by
    intro j b
    exact (mount n).blank _ (Glass.right program) (room n) _ (by unfold q extent at b;omega)
  exact (dark g (elapsed n i u)).2 _ (by unfold q;omega)

end Rule30.ForwardLoom.Pivot
