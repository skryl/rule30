import Rule30.ForwardLoomCadenceWindow

/-! The same preinstalled board serves every prefix for a given
suffix. Prefix selection just advances along one ordinary Rule 30
orbit in the moving frame. -/
namespace Rule30.ForwardLoom.Cadence
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word dark)
open Spark.Source (program)
open Ruler (frame)

variable (n : Nat) (u v : Word)

def baseRow := (mount n).physical (rate n*initial n v)
def board := frame (baseRow n v) (elapsed n u)
def address := station (total n) (elapsed n u)
def pin := port (total n) (elapsed n u)
def report := miss (ticks n u) (address n u)
def extent := (mount n).width (Glass.right program)

theorem gate : Spark.Gate (baseRow n v) (total n) :=
  (mount n).opening _

theorem opening (h : u.length=span n) :
    Window (board n u v) (ticks n u) (address n u) :=
  shifted (gate n v) (sum n h) (multiple n u)

theorem shape (h : u.length=span n) :
    pin n u+↑(elapsed n u)=159+104*↑(total n) ∧
    report n u+3*elapsed n u=314+209*total n := by
  have g := sum n h
  exact ⟨(socket (show elapsed n u≤total n by omega) (multiple n u)).trans
    (Spark.geometry _),timing g (multiple n u)⟩

theorem actual (h : u.length=span n) :
    run (board n u v) (ticks n u) (pin n u)=value n v := by
  have z : (mount n).t=(mount n).ref.P*(rate n*budget n) := by
    change total n=(panel n).P*_
    rw [dyadic,total,period,Nat.mul_assoc]
  have g := (mount n).contact (rate n*initial n v) z
  rw [←Nat.mul_add] at g
  exact (retained (sum n h) (multiple n u) (baseRow n v)).trans g

theorem blank (i : Int) (l : site 0+↑(extent n)≤i) : board n u v i=false := by
  let r := site 0+↑(extent n)-1
  have g : ∀j>r,baseRow n v j=false := by
    intro j b
    exact (mount n).blank _ (Glass.right program) (room n) _ (by unfold r extent at b;omega)
  exact (dark g (elapsed n u)).2 _ (by unfold r;omega)

end Rule30.ForwardLoom.Cadence
