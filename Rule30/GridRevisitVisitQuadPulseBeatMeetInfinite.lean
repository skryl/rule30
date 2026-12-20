import Rule30.GridRevisitVisitQuadPulseBeatMeetGrowth

/-!
After the selected turn the same orbit gains pulses forever or remains at zero. At every earlier turn the remaining pulse count is still present. A one-cell assignment to the live conjunction changes the choice for the entire infinite future.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Ruler (frame)
open Three (East western)

def drive (h k : Nat) (b : Bool) (s : Tape) :=
  board (Rec.concat (western (Meet.load h 0)) (width h) (delay k (plate b s)))

def start (h k : Nat) (b : Bool) := drive h k b Wake.stock

variable {h k : Nat}

theorem initial (h k : Nat) (b : Bool) (s : Tape) :
    East (drive h k b s) 4 ∧ Remain (drive h k b s) (width h) h ∧
    drop (western (drive h k b s)) (width h)=delay k (plate b s) := by
  have q : East (drive h k b s) 4 := (installed _).1
  refine ⟨q,?_,by rw [drive,(installed _).2,Rec.tail]⟩
  have e : ∀p : Int,p≥1-↑(width h) → drive h k b s p=Meet.load h 0 p := by
    intro p l
    by_cases z : 0<p
    · exact (q p z).trans ((exterior h 0).1 p z).symm
    let r := (-p).toNat
    rw [show p= -↑r by unfold r;omega]
    change western (drive h k b s) r=western (Meet.load h 0) r
    rw [drive,(installed _).2]
    exact if_pos (by unfold r;omega)
  intro t v
  rw [←front h 0 t v,trit,trit,Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]

theorem setup (l : k≤h) (b : Bool) (s : Tape) :
    let x := frame (drive h k b s) (96*k)
    Shows x (width h) (trigger (decide (k<h))) ∧ drop (western x) (width h)=plate b s := by
  obtain ⟨e,g,p⟩ := initial h k b s
  have a : Remain (drive h k b s) (width h) (k+(h-k)) := by rw [Nat.add_sub_of_le l];exact g
  rw [show decide (k<h)=decide (0<h-k) by simp;omega]
  exact ⟨a.advance.input,by rw [a.supply e (space _),p,delay,Repeat.packed]⟩

theorem remaining (h k : Nat) (b : Bool) (s : Tape) (d : Nat) (l : d≤h) :
    Remain (frame (drive h k b s) (96*d)) (width h) (h-d) :=
  Remain.advance (by rw [Nat.add_sub_of_le l];exact (initial h k b s).2.1)

theorem forever (l : k≤h) (b : Bool) :
    let x := start h k b
    let w := width h
    let z := decide (k<h) && b
    western (frame x (96*k+40)) (w+30)=z ∧
    (∀i,Growing (frame x (96*k+140)) (w+223) z i) ∧
    ∀v i,Growing (frame (force (frame x (96*k+40)) (w+30) v) 100) (w+223) v i := by
  obtain ⟨f,g⟩ := setup l b Wake.stock
  obtain ⟨a,q,r⟩ := activate (space _) f g
  dsimp only
  rw [Ruler.add,Ruler.add]
  exact ⟨a,q.forever,fun v => (r v).forever⟩

theorem inspect (l : k≤h) (b : Bool) (i : Nat) (d : 0<i) :
    frame (start h k b) (96*k+148+96*i) (2-↑(width h+223+152*i:Nat))=(decide (k<h) && b) := by
  rw [show 96*k+148+96*i=96*k+140+(96*i+8) by omega,Ruler.add]
  exact ((forever l b).2.1 i).raw d

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
