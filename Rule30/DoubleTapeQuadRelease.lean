import Rule30.DoubleTapeQuadPhase

/-!
The four markers become distinct packets after 195 ticks and
a westward shift of 92 sites. The first two turns use the delayed
observations for phases one and two. All other turns use widths only.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
open Two.Feedback Control Routing.Op Ruler
open Rule30.Plan.Packed (join)

set_option Elab.async false

abbrev port := Three.Cards.port
def rest := [165213,313444,521145,458336,64517,107069,67188,240207,266297,376337,140453,140453,140453]
def exitCodes := 298095::422547::rest
def unpack (y : Row) := Dense.load exitCodes y

private def n₁ (q : State) := [5,17,26,35][q.val]!
private def n₂ (q : State) := [7,17,33,33][q.val]!
private def v₁ (q : State) := [4,82414,49603054,1727324654][q.val]!
private def v₂ (q : State) := [46,59442,7894071346,6820329522][q.val]!

theorem exit_safe : exitCodes.all Dense.safe=true := by decide +kernel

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

private theorem first (h : Mode x q) (l : Fits (port x 0) (-19) 19 298095) :
    Fits (port x 1) 0 (n₁ q) (v₁ q) := by
  have a : Fits (port x 0) 0 (width q) (raw q) := by
    intro i hi
    rw [port,Three.Cards.port,Recurrent.frame_zero,shift,show 0+↑i+ -2= -2+↑i by omega,h.now _ hi]
  have f := l.join a (by decide)
  apply moveCard (n:=0)
  rcases cases4 q with rfl|rfl|rfl|rfl
  · exact stride f "31333" (by decide) (by decide +kernel)
  · have low : Fits (frame (port x 0) 9) (-19) 19 156608 :=
      stride f "333" (by decide) (by decide +kernel)
    have high : Fits (frame (port x 0) 9) 0 4 8 := by
      intro i hi
      rw [port,Three.Cards.port.ray,move,shift,←Ruler.add,
        show (0:Int)+↑i+(-2-19*↑(0:Nat))= -2+↑i by omega]
      exact h.later _ hi
    rw [show 13=9+4 by decide,Ruler.add]
    exact stride (low.join high (by decide)) "13" (by decide) (by decide +kernel)
  · exact stride f "13333" (by decide) (by decide +kernel)
  exact stride f "33331" (by decide) (by decide +kernel)

private theorem second (h : Mode x q) (l : Fits (port x 1) (-19) 19 422547)
    (a : Fits (port x 1) 0 (n₁ q) (v₁ q)) :
    Fits (port x 2) 0 (n₂ q) (v₂ q) := by
  have f := l.join a (by decide)
  apply moveCard (n:=1)
  rcases cases4 q with rfl|rfl|rfl|rfl
  · exact stride f "33133" (by decide) (by decide +kernel)
  · exact stride f "31333" (by decide) (by decide +kernel)
  case inr.inr.inr => exact stride f "13333" (by decide) (by decide +kernel)
  have low : Fits (frame (port x 1) 5) (-19) 38 266508432087 :=
    stride f "311" (by decide) (by decide +kernel)
  have high : Fits (frame (port x 1) 5) 19 6 35 := by
    intro i hi
    rw [port,Three.Cards.port.ray,move,shift,←Ruler.add,
      show (19:Int)+↑i+(-2-19*↑(1:Nat))= -2+↑i by omega]
    exact h.later _ hi
  rw [show 13=5+8 by decide,Ruler.add]
  exact stride (low.join high (by decide)) "1313" (by decide) (by decide +kernel)


private def plans (q : State) : Dense.Steps :=
  [[(7,"13333"),(9,"13333"),(10,"13333"),(12,"13333"),(12,"13333"),(10,"13333"),(12,"31333"),(11,"1133131"),(13,"31333"),(14,"33133"),(15,"13333"),(17,"13333"),(19,"13333")],
   [(18,"31333"),(17,"13333"),(17,"31333"),(18,"13333"),(18,"13333"),(20,"33331"),(21,"13333"),(18,"33133"),(21,"33133"),(21,"13333"),(20,"31333"),(19,"33313"),(22,"13333")],
   [(34,"33133"),(36,"33133"),(35,"33331"),(36,"13333"),(39,"33133"),(41,"31333"),(40,"13333"),(41,"1313311"),(42,"33331"),(43,"13333"),(42,"13333"),(39,"13333"),(40,"31333")],
   [(34,"13333"),(34,"13333"),(35,"13333"),(37,"33133"),(37,"13333"),(37,"13333"),(39,"13333"),(40,"13333"),(39,"13333"),(39,"13333"),(42,"33313"),(41,"13333"),(42,"13333")]][q.val]!

set_option maxHeartbeats 4000000 in
private theorem checked (q : State) :
    Five.check (label q) rest (plans q) (n₂ q) (v₂ q)=true := by
  decide +revert +kernel

private theorem issue {w : Nat} {qs : List Nat} (safe : Dense.safe w=true)
    (h : LeftEq (port x n) (Dense.load (w::qs) y)) :
    Fits (port x n) (-19) 19 w ∧ LeftEq (port x (n+1)) (Dense.load qs y) := by
  obtain ⟨f,g⟩ := readied (Dense.shielded safe) h
  refine ⟨fun _ hi => (f _ hi).symm,?_⟩
  rw [port,Three.Cards.port,Recurrent.frame_add]
  intro i hi
  have u := g i hi
  change run (port x n) 13 (i+13-19)=_ at u
  rw [show i+13-19=i-6 by omega] at u
  exact u

theorem release (l : Down x (unpack y)) (h : Mode x q) :
    Five.Held (port x 15) y (label q) := by
  have a : LeftEq (port x 0) (Dense.load (298095::422547::rest) y) := by
    rw [port,Three.Cards.port,Recurrent.frame_zero];exact l
  have e := exit_safe
  simp only [exitCodes,List.all_cons,Bool.and_eq_true] at e
  obtain ⟨b,g⟩ := issue e.1 a
  obtain ⟨c,r⟩ := issue e.2.1 g
  have z := second h c (first h b)
  have u := Five.run_all (qs:=rest) (ps:=plans q) (s:=label q) e.2.2 r
    (fun j hj => (z j hj).symm) (checked q)
  rw [port,Three.Cards.port,show 15=2+13 by decide,Recurrent.frame_add]
  exact u

theorem at195 (x : Row) : port x 15=Five.Guarded.after x 195 287 := Three.Cards.port.ray x 15

theorem unpack.pins {n : Nat} (e : Pins x n y) : Pins (unpack x) (285+n) (unpack y) :=
  Dense.pins exit_safe e

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Quad
