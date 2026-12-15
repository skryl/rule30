import Rule30.DoubleTapeThreeBridge

/-!
The inverse interface uses all three modes, including both delayed
phase readings. At 39 ticks it leaves the original three distinct
packets and the whole requested lower tape. Its origin is 20 sites
to the left of the entry station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
open Two.Feedback Control Routing.Op Ruler
open Rule30.Plan.Packed (join)
set_option Elab.async false

def exitCodes := [416247,366066,157879]
def unpack (y : Row) := Dense.load exitCodes y
def port (x : Row) (n : Nat) := Recurrent.frame (shift x (-2)) n

private def n₁ (q : State) := [5,17,26][q.val]!
private def n₂ (q : State) := [7,13,34][q.val]!
private def v₁ (q : State) := [11,17139,49799923][q.val]!
private def v₂ (q : State) := [43,1503,16451689631][q.val]!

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

theorem port.ray (x : Row) (n : Nat) :
    port x n=shift (frame x (13*n)) (-2-19*n) := by
  funext i
  rw [port,Recurrent.frame,show run (shift x (-2)) (13*n) (i-6*n)=
    frame (shift x (-2)) (13*n) (i-6*n-↑(13*n:Nat)) by rw [frame,Int.sub_add_cancel],
    move,shift,shift]
  congr 1 <;> omega

private theorem moveCard (h : Fits (frame (port x n) 13) (-19) m a) :
    Fits (port x (n+1)) 0 m a := by
  intro i hi
  have v := h _ hi
  rw [port.ray,move,shift,←Ruler.add] at v
  rw [port.ray,shift,Nat.mul_succ,
    show (0:Int)+↑i+(-2-19*↑(n+1:Nat))= -19+↑i+(-2-19*↑n) by omega]
  exact v

private theorem first (h : Mode x q) (l : Fits (port x 0) (-19) 19 416247) :
    Fits (port x 1) 0 (n₁ q) (v₁ q) := by
  have a : Fits (port x 0) 0 (width q) (raw q) := by
    intro i hi
    rw [port,Recurrent.frame_zero,shift,show 0+↑i+ -2= -2+↑i by omega,h.now _ hi]
  have f := l.join a (by decide)
  apply moveCard (n:=0)
  rcases (show ∀ r : State, r=0 ∨ r=1 ∨ r=2 by decide) q with rfl|rfl|rfl
  · exact stride f "31333" (by decide) (by decide +kernel)
  · have low : Fits (frame (port x 0) 9) (-19) 19 50916 :=
      stride f "333" (by decide) (by decide +kernel)
    have high : Fits (frame (port x 0) 9) 0 4 8 := by
      intro i hi
      rw [port.ray,move,shift,←Ruler.add,
        show (0:Int)+↑i+(-2-19*↑(0:Nat))= -2+↑i by omega]
      exact h.later _ hi
    rw [show 13=9+4 by decide,Ruler.add]
    exact stride (low.join high (by decide)) "13" (by decide) (by decide +kernel)
  exact stride f "13333" (by decide) (by decide +kernel)

private theorem second (h : Mode x q) (l : Fits (port x 1) (-19) 19 366066)
    (a : Fits (port x 1) 0 (n₁ q) (v₁ q)) :
    Fits (port x 2) 0 (n₂ q) (v₂ q) := by
  have f := l.join a (by decide)
  apply moveCard (n:=1)
  rcases (show ∀ r : State, r=0 ∨ r=1 ∨ r=2 by decide) q with rfl|rfl|rfl
  · exact stride f "33133" (by decide) (by decide +kernel)
  · exact stride f "13333" (by decide) (by decide +kernel)
  have low : Fits (frame (port x 1) 5) (-19) 38 156154312493 :=
    stride f "311" (by decide) (by decide +kernel)
  have high : Fits (frame (port x 1) 5) 19 6 35 := by
    intro i hi
    rw [port.ray,move,shift,←Ruler.add,
      show (19:Int)+↑i+(-2-19*↑(1:Nat))= -2+↑i by omega]
    exact h.later _ hi
  rw [show 13=5+8 by decide,Ruler.add]
  exact stride (low.join high (by decide)) "1313" (by decide) (by decide +kernel)

private theorem third (l : Fits (port x 2) (-19) 19 157879)
    (a : Fits (port x 2) 0 (n₂ q) (v₂ q)) :
    Fits (port x 3) 0 8 (Five.packet (label q)) := by
  have f := l.join a (by decide)
  apply moveCard (n:=2)
  rcases (show ∀ r : State, r=0 ∨ r=1 ∨ r=2 by decide) q with rfl|rfl|rfl <;>
    exact stride f "13333" (by decide) (by decide +kernel)

private theorem issue {w : Nat} {qs : List Nat} (safe : Dense.safe w=true)
    (h : LeftEq (port x n) (Dense.load (w::qs) y)) :
    Fits (port x n) (-19) 19 w ∧ LeftEq (port x (n+1)) (Dense.load qs y) := by
  obtain ⟨f,g⟩ := readied (Dense.shielded safe) h
  refine ⟨fun _ hi => (f _ hi).symm,?_⟩
  rw [port,Recurrent.frame_add]
  intro i hi
  have u := g i hi
  change run (port x n) 13 (i+13-19)=_ at u
  rw [show i+13-19=i-6 by omega] at u
  exact u

theorem release (l : Down x (unpack y)) (h : Mode x q) :
    Five.Held (port x 3) y (label q) := by
  have a : LeftEq (port x 0) (Dense.load [416247,366066,157879] y) := by
    rw [port,Recurrent.frame_zero];exact l
  have e := exit_safe
  simp only [exitCodes,List.all_cons,Bool.and_eq_true] at e
  obtain ⟨b,g⟩ := issue e.1 a
  obtain ⟨c,r⟩ := issue e.2.1 g
  obtain ⟨d,u⟩ := issue e.2.2.1 r
  have v := third (q:=q) d (second h c (first h b))
  exact ⟨u,fun _ hi => (v _ hi).symm⟩

theorem port.at39 (x : Row) : port x 3=Five.Guarded.after x 39 59 := port.ray x 3

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Cards
