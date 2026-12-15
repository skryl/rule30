import Rule30.ForwardLoomFoldRate

/-! One physical receiver per length. Every accepted tape at
that length starts in a different moving frame of the same row. -/
namespace Rule30.ForwardLoom.Fold
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word dark)
open Spark.Source (program)
open Ruler (frame)
open Cadence (Window station port miss shifted socket timing retained)

variable (n : Nat) (w : Word)

def baseRow := (mount n).physical (rate n*initial n w)
def commonRow := (mount n).physical (rate n*cycle n)
def board := frame (baseRow n w) (elapsed n w)
def address := station (limitTime n) (elapsed n w)
def pin := port (limitTime n) (elapsed n w)
def report := miss (ticks n w) (address n w)
def extent := (mount n).width (Glass.right program)

theorem sameBoard {b c : Nat} {s : Cadence.Flags} (h : Valid n b s) (l : c≤n) (a : b≤c) :
    board n (input n b c s)=frame (commonRow n) (elapsed n (input n b c s)) := by
  have g := phase n h l
  rw [show b-c=0 by omega,shift,show diff 0=0 from rfl,Nat.mul_zero,Nat.add_zero] at g
  rw [board,baseRow,g];rfl

theorem gate : Spark.Gate (baseRow n w) (limitTime n) :=
  (mount n).opening (rate n*initial n w)

theorem opening (h : w.length=size n) (u : 0<n) :
    Window (board n w) (ticks n w) (address n w) :=
  shifted (gate n w) (sum n u h) (multiple n w)

theorem geometry (h : w.length=size n) (u : 0<n) :
    pin n w+↑(elapsed n w)=159+104*↑(limitTime n) ∧
    report n w+3*elapsed n w=314+209*limitTime n := by
  have g := sum n u h
  exact ⟨(socket (show elapsed n w≤limitTime n by omega) (multiple n w)).trans
    (Spark.geometry _),timing g (multiple n w)⟩

theorem actual (h : w.length=size n) (u : 0<n) :
    run (board n w) (ticks n w) (pin n w)=value n w := by
  have z : (mount n).t=(mount n).ref.P*(rate n*budget n) := by
    change limitTime n=(panel n).P*_
    rw [power,limitTime,period,Nat.mul_assoc]
  have g := (mount n).contact (rate n*initial n w) z
  rw [←Nat.mul_add] at g
  exact (retained (sum n u h) (multiple n w) (baseRow n w)).trans g

theorem blank (r : Int) (l : site 0+↑(extent n)≤r) : board n w r=false := by
  let q := site 0+↑(extent n)-1
  have g : ∀j>q,baseRow n w j=false := by
    intro j b
    exact (mount n).blank _ (Glass.right program) (room n) _ (by unfold q extent at b;omega)
  exact (dark g (elapsed n w)).2 _ (by unfold q;omega)

end Rule30.ForwardLoom.Fold
