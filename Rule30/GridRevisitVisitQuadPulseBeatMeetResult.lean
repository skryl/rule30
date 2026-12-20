import Rule30.GridRevisitVisitQuadPulseBeatMeetView

/-!
Countdown threshold and a toggle bit launch a physical NAND marker. Any programmed payload follows on the same orbit. The threshold is fixed at installation. All residual lengths, including zero, are covered by the same receiver.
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
open Three (western)
open Ruler (frame)
open Arithmetic (Agree)

def Carries (x : Row) (r : Nat) (z : Bool) (m : Nat) (s : Tape) :=
  Shows x r (Field.register z) ∧ Agree m (drop (western x) r) s

def Armed (x : Row) (w : Nat) (a b : Bool) (m : Nat) (s : Tape) :=
  2≤w ∧ Shows x w (trigger a) ∧ Agree (223+m) (drop (western x) w) (plate b s)

variable {x : Row} {w m h j k : Nat} {a b : Bool} {s : Tape}

def Sent (x : Row) (r : Nat) (z : Bool) (s : Tape) :=
  Shows x r (Field.register z) ∧ drop (western x) r=s

theorem deliver (e : 2≤w) (h : Shows x w (trigger a)) (g : drop (western x) w=plate b s) :
    western (frame x 40) (w+30)=(a && b) ∧
    Sent (frame x 140) (w+223) (!(a && b)) s ∧
    ∀z,Sent (frame (force (frame x 40) (w+30) z) 100) (w+223) (!z) s := by
  let n := 400
  have q := view x n
  have f := (q.history e (u:=trigger a)
    (by cases a <;> decide : 0+2*(trigger a).length≤400)).mpr h
  have d := (q.tail (w:=w) (by omega)).trans g
  have hn : 2≤n+w := by omega
  obtain ⟨u,l⟩ := marker hn f d
  rw [Nat.add_assoc] at u l
  have len (z : Bool) : (Field.register z).length≤12 := by cases z <;> decide
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · have y := (prepare hn f d).gate
    rw [Nat.add_assoc] at y
    change drop (western (frame x 40)) (w+30) 0=_
    rw [←(q.advance 40).tail (by unfold n;omega)]
    exact y
  · exact ((q.advance 140).history (by omega) (by have := len (!(a && b));unfold n;omega)).mp u.future
  · rw [←(q.advance 140).tail (by unfold n;omega),l]
  intro z
  have k := ((q.advance 40).edit (w+30) z).advance 100
  obtain ⟨v,r⟩ := forceMarker hn f d z
  rw [Nat.add_assoc n w 30,Nat.add_assoc n w 223] at v r
  refine ⟨(k.history (by omega) (by have := len (!z);unfold n;omega)).mp v.future,?_⟩
  rw [←k.tail (by unfold n;omega),r]

theorem Armed.result (p : Armed x w a b m s) :
    western (frame x 40) (w+30)=(a && b) ∧
    Carries (frame x 140) (w+223) (!(a && b)) m s ∧
    ∀z,Carries (frame (force (frame x 40) (w+30) z) 100) (w+223) (!z) m s := by
  obtain ⟨u,e,g⟩ := extend p.2.2
  obtain ⟨v,q,c⟩ := deliver p.1 p.2.1 e
  exact ⟨v,⟨q.1,by rw [q.2];exact g⟩,fun z => ⟨(c z).1,by rw [(c z).2];exact g⟩⟩

def input (h j k : Nat) (b : Bool) (m : Nat) (s : Tape) :=
  place h j k (223+m) (plate b s)

theorem armed (l : k≤h) (j : Nat) (b : Bool) (m : Nat) (s : Tape) :
    Armed (frame (input h j k b m s) (96*k)) (width h) (decide (k<h)) b m s := by
  obtain ⟨_,r,g⟩ := present l j (223+m) (plate b s)
  rw [show decide (k<h)=decide (0<h-k) by simp;omega]
  exact ⟨space _,r.input,g⟩

theorem launchNand (l : k≤h) (d : 223+m≤room j) (b : Bool) (s : Tape) :
    let x := input h j k b m s
    let w := width h
    (∀u,Active (frame x (96*u)) (w+port (j+u)) (j+u) false) ∧
    western (frame x (96*k+40)) (w+30)=(decide (k<h) && b) ∧
    Carries (frame x (96*k+140)) (w+223) (!(decide (k<h) && b)) m s ∧
    ∀z,Carries (frame (force (frame x (96*k+40)) (w+30) z) 100) (w+223) (!z) m s := by
  dsimp only
  rw [Ruler.add,Ruler.add]
  exact ⟨outer _ _ _ _ _ d,(armed l _ _ _ _).result⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
