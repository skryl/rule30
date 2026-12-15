import Rule30.CompassBellApertureSevenSoundFamily
import Rule30.ForwardLoomLens

/-! Take a moving frame at a multiple of 533 before the contact.
The signal site, the local receiver and the unedited orbit all
shift together. The observer remains fixed at its original sites. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Frame
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry

theorem moved (x : Row) (d t : Nat) (i : Int) :
    run (Ruler.frame x d) t i=run x (d+t) (i+↑d) := by
  have a := congrFun (Ruler.add x d t) (i-↑t)
  rw [Ruler.frame,Ruler.frame,Int.sub_add_cancel,
    show i-↑t+↑(d+t:Nat)=i+↑d by omega] at a
  exact a.symm

variable {x : Row} {d t u : Nat} {b : Bool}

theorem offset (e : 533*d+u=t) :
    Shell.base u (40*d)+↑(533*d:Nat)=Shell.base t 0 := by
  unfold Shell.base Shell.distance Canal.site;omega

theorem shifted (a : Shell.At x t 0 b) (e : 533*d+u=t) :
    Shell.At (Ruler.frame x (533*d)) u (40*d) b := by
  have y := offset e
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    rw [moved,e,show Shell.base u (40*d)-↑i+↑(533*d:Nat)=Shell.base t 0-↑i by omega]
    exact a.1.1 _
  · intro i l
    rw [moved,e,show Shell.base u (40*d)+1+↑i+↑(533*d:Nat)=Shell.base t 0+1+↑i by omega]
    exact a.1.2 _ l
  rw [moved,e,show Shell.base u (40*d)+33+↑(533*d:Nat)=Shell.base t 0+33 by omega]
  exact a.2

theorem blank (z : Shell.Strip) (t : Nat) (i : Int) (l : ↑z.width<i) :
    Ruler.frame z.x t i=false := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];exact z.right i l
  | succ t ih =>
    rw [Ruler.add]
    change localRule (Ruler.frame z.x t (i+1-1)) (Ruler.frame z.x t (i+1))
      (Ruler.frame z.x t (i+1+1))=false
    rw [ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

def change (z : Shell.Strip) (a : Shell.Prepared (run z.x t) (Shell.base t 0))
    (e : 533*d+u=t) : Shell.Strip where
  x := Ruler.frame z.x (533*d)
  width := z.width
  left := Shell.start (shifted (x:=z.x) (t:=t) ⟨a,rfl⟩ e)
  right := blank z _

theorem timing (e : 533*d+u=t) (j : Nat) :
    Shell.date u (40*d+j)+2210*d=Shell.date t j := by
  unfold Shell.date;omega

theorem atPort (e : 533*d+u=t) :
    Later.line t+↑u=Shell.base u (40*d)+33 := by
  have := offset e
  unfold Later.line;omega

end Rule30.Watched.Control.Seven.Edge.Sound.Frame
