import Rule30.QueueDialHarpPulse

/-! Starting at either ordinary contact value, a single edit changes the first bit and preserves the second one. All eastern continuations are allowed. -/
namespace Rule30.Penta.Dial.Harp
open Rule30.Two.Feedback
open Five (Live Held packet act eval)
open Print (stepBy)
open Routing Routing.Op
open Control hiding Word Live
set_option maxRecDepth 5200
set_option maxHeartbeats 260000
set_option Elab.async false
variable {x y : Row} {a b c : Bool} {u v w : List Bool}
open Packet Stride Plan.Packed
open Quint (pick)

private theorem carry {ps : Dense.Steps} (h : Held x (row y) (before a b))
    (d : Bool) (p : valid a b d ps=true) :
    Held (sent x d) y (after (a ^^ d) b) := by
  match ps with
  | [] => contradiction
  | [_] => contradiction
  | (m,u)::(n,v)::qs =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at p
    obtain ⟨⟨⟨⟨p1,p2⟩,p3⟩,p4⟩,p5⟩ := p
    obtain ⟨z,w⟩ := front h d
    have f := Stride.sound z p2
    rw [p1] at f
    have t : Has (write x d) (-11) m (modified a b d) := by
      cases d
      · exact f
      exact Recurrent.changed f 10
    have e := Stride.sound t p4
    rw [p3] at e
    have g : Has (resume x d) 0 n (evolve (modified a b d) 5) := by
      intro i l
      rw [e i l,resume]
      congr 1 <;> omega
    exact Five.run_all (qs:=tail) (ps:=qs) (by decide +kernel) w g p5

theorem feedback (h : Held x (row y) (before a b)) (d : Bool) :
    Held (sent x d) y (after (a ^^ d) b) := carry h d (checked a b d)

theorem rotated {s : Digit} (h : Held x (Baton.spin.load y) s) :
    Held (Recurrent.frame x 1) y (s+1) := by
  have p : Baton.spin.turn x=Recurrent.frame x 1 := by
    funext i
    change run x 13 (i+13-19)=run x 13 (i-6)
    rw [show i+13-19=i-6 by omega]
  rw [←p]
  exact Baton.rotated h

def register (a b : Bool) := Quint.encode a (a ^^ b)
def pre := [true]
def post := [false,true,false,false,false,true,false]

theorem prior (a b : Bool) :
    Five.eval pre (Seesaw.phase a (a ^^ b) false false+1)=before a b := by
  decide +revert +kernel

theorem later (a b : Bool) :
    Five.eval post (after a b)+1+1=register b a := by decide +revert +kernel

end Rule30.Penta.Dial.Harp
