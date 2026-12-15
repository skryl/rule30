import Rule30.DoubleTapePentPhase

/-!
The first three turns combine ordinary packet strides with
timed readings of the arriving marker. Higher continuation bits
remain unrestricted in every case.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

abbrev port := Three.Cards.port
private def n₁ (q : State) := [4,17,27,38,48][q.val]!
private def n₂ (q : State) := [7,16,34,45,57][q.val]!
def n₃ (q : State) := [9,12,36,49,63][q.val]!
private def v₁ (q : State) := [8,61678,49762542,173526175982,196711229640942][q.val]!
private def v₂ (q : State) := [114,31615,8909235839,31186076837503,79547866997597823][q.val]!
def v₃ (q : State) := [76,56,460130480,320634801162416,6102557392399829168][q.val]!

variable {x y : Row} {n m t u a b : Nat} {j : Int} {q : State}

private theorem stride (f : Fits x j n a) (p : String)
    (len : Rule30.Stride.elapsed (Rule30.Stride.parse p)=t)
    (ok : Rule30.Stride.checkSteps b m n a (Rule30.Stride.parse p)=true) :
    Fits (frame x t) j m b := by
  have r := Rule30.Stride.sound (r:=x) (i:=j) (fun i hi => (f i hi).symm) ok
  rw [len] at r
  intro i hi
  rw [frame,show j+↑i+↑t=j+↑t+↑i by omega]
  exact (r i hi).symm

private theorem moveCard (h : Fits (frame (port x n) 13) (-19) m a) :
    Fits (port x (n+1)) 0 m a := by
  intro i hi
  have v := h _ hi
  rw [port,Three.Cards.port.ray,move,shift,←Ruler.add] at v
  rw [port,Three.Cards.port.ray,shift,Nat.mul_succ,
    show (0:Int)+↑i+(-2-19*↑(n+1:Nat))= -19+↑i+(-2-19*↑n) by omega]
  exact v

private theorem fresh (h : Mode x q) {k : Nat} (p : 0<k) (l : k≤q.val)
    (t n : Nat) (eq : 13*n+t=atLeg q k) :
    Fits (frame (port x n) t) (19*n) (lead q k+2) (value q k) := by
  intro i hi
  rw [port,Three.Cards.port.ray,move,shift,←Ruler.add,eq,
    show (19:Int)*n+↑i+(-2-19*n)= -2+↑i by omega]
  exact h.later k p l i hi

private theorem first (h : Mode x q) (l : Fits (port x 0) (-19) 19 443945) :
    Fits (port x 1) 0 (n₁ q) (v₁ q) := by
  have a : Fits (port x 0) 0 (width q) (raw q) := by
    intro i hi
    rw [port,Three.Cards.port,Recurrent.frame_zero,shift,show 0+↑i+ -2= -2+↑i by omega,h.now _ hi]
  have f := l.join a (by decide)
  apply moveCard (n:=0)
  rcases cases5 q with rfl|rfl|rfl|rfl|rfl
  · exact stride f "31333" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 0) 9) (-19) 19 12796 :=
      stride f "333" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 0) 9) 0 4 8 :=
      fresh (k:=1) h (by decide) (by decide) 9 0 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=9+4 by decide,Ruler.add]
    exact stride joined1 "13" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 0) 8) (-19) 19 508199 :=
      stride f "1331" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 0) 8) 0 15 18087 :=
      fresh (k:=1) h (by decide) (by decide) 8 0 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=8+5 by decide,Ruler.add]
    exact stride joined1 "131" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 0) 7) (-19) 19 66009 :=
      stride f "331" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 0) 7) 0 26 37042393 :=
      fresh (k:=1) h (by decide) (by decide) 7 0 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=7+6 by decide,Ruler.add]
    exact stride joined1 "33" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 0) 6) (-19) 19 458337 :=
      stride f "33" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 0) 6) 0 37 75862822678 :=
      fresh (k:=1) h (by decide) (by decide) 6 0 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=6+7 by decide,Ruler.add]
    exact stride joined1 "133" (by decide) (by decide +kernel)

private theorem second (h : Mode x q) (l : Fits (port x 1) (-19) 19 461454)
    (a : Fits (port x 1) 0 (n₁ q) (v₁ q)) :
    Fits (port x 2) 0 (n₂ q) (v₂ q) := by
  have f := l.join a (by decide)
  apply moveCard (n:=1)
  rcases cases5 q with rfl|rfl|rfl|rfl|rfl
  · exact stride f "13333" (by decide) (by decide +kernel)
  · exact stride f "13333" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 1) 5) (-19) 38 139235314021 :=
      stride f "113" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 1) 5) 19 6 35 :=
      fresh (k:=2) h (by decide) (by decide) 5 1 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=5+8 by decide,Ruler.add]
    exact stride joined1 "1331" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 1) 4) (-19) 38 272933697158 :=
      stride f "31" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 1) 4) 19 17 72348 :=
      fresh (k:=2) h (by decide) (by decide) 4 1 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=4+9 by decide,Ruler.add]
    exact stride joined1 "333" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 1) 3) (-19) 38 40534885752 :=
      stride f "3" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 1) 3) 19 28 148169575 :=
      fresh (k:=2) h (by decide) (by decide) 3 1 (by decide)
    have joined1 := low1.join high1 (by decide)
    have low2 : Fits (frame (port x 1) 13) (-19) 38 124873352831 := by
      rw [show 13=3+10 by decide,Ruler.add]
      exact stride joined1 "1333" (by decide) (by decide +kernel)
    have high2 : Fits (frame (port x 1) 13) 19 19 289393 :=
      fresh (k:=3) h (by decide) (by decide) 13 1 (by decide)
    have joined2 := low2.join high2 (by decide)
    exact joined2

private theorem third (h : Mode x q) (l : Fits (port x 2) (-19) 19 514070)
    (a : Fits (port x 2) 0 (n₂ q) (v₂ q)) :
    Fits (port x 3) 0 (n₃ q) (v₃ q) := by
  have f := l.join a (by decide)
  apply moveCard (n:=2)
  rcases cases5 q with rfl|rfl|rfl|rfl|rfl
  · exact stride f "33313" (by decide) (by decide +kernel)
  · exact stride f "33313" (by decide) (by decide +kernel)
  · exact stride f "13333" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 2) 1) (-19) 57 78521012710286873 :=
      stride f "1" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 2) 1) 38 8 141 :=
      fresh (k:=3) h (by decide) (by decide) 1 2 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=1+12 by decide,Ruler.add]
    exact stride joined1 "3333" (by decide) (by decide +kernel)
  · have low1 : Fits (frame (port x 2) 10) (-19) 57 113416249325894546 :=
      stride f "1333" (by decide) (by decide +kernel)
    have high1 : Fits (frame (port x 2) 10) 38 10 565 :=
      fresh (k:=4) h (by decide) (by decide) 10 2 (by decide)
    have joined1 := low1.join high1 (by decide)
    rw [show 13=10+3 by decide,Ruler.add]
    exact stride joined1 "3" (by decide) (by decide +kernel)

theorem prepare (h : Mode x q)
    (a : Fits (port x 0) (-19) 19 443945) (b : Fits (port x 1) (-19) 19 461454)
    (c : Fits (port x 2) (-19) 19 514070) :
    Fits (port x 3) 0 (n₃ q) (v₃ q) :=
  third h c (second h b (first h a))

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent
