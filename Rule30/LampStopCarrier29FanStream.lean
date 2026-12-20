import Rule30.LampStopCarrier29Fan

/-! Any number of fresh independent operands compute all truth tables with one common preceding count. -/
namespace Rule30.LampStop.Carrier29.Fan
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def pairs : List Bool → List Bool
  | [] => []
  | b::v => b::(!b)::pairs v

theorem span (v : List Bool) : (pairs v).length=2*v.length ∧ cost (pairs v)=1005*v.length := by
  induction v with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v ih =>
    rw [pairs,cons,cons,List.length_cons,List.length_cons,List.length_cons,ih.1,ih.2]
    cases b <;> simp [charge] <;> omega

theorem join (u v : List Bool) : pairs (u++v)=pairs u++pairs v := by
  induction u with
  | nil => rfl
  | cons b u ih => rw [List.cons_append,pairs,ih,pairs,List.cons_append,List.cons_append]

def Gates (x : Row) (t n h : Nat) (b : Bool) :=
  ∀op : Op,
    frame x (t+age op) (site n op)=gate op (decide (h=0)) b ∧
    frame x (t+29*h+age op) (site n op)=gate op true b

variable {x : Row} {n t p h : Nat} {b : Bool} {v : List Bool}

theorem outputs (l : 2≤n) (s : Slot x n b p) (a : Arrival x n p (t+29*h)) :
    Gates x t n h b := by
  intro op
  refine ⟨compute l s a op,?_⟩
  rw [Ruler.add _ (t+29*h)]
  exact (active l a.active (a.packed (v:=[b]) ⟨s,trivial⟩).1 op).1

theorem stream (u : List Bool) (l : 2≤n) (a : Arrival x n p (t+29*h))
    (s : Packed x n p (pairs (u++b::v))) :
    Gates x (t+1005*u.length) (n+1430*u.length) h b := by
  rw [join] at s
  obtain ⟨f,g⟩ := a.through l s
  rw [(span u).1,(span u).2,show n+715*(2*u.length)=n+1430*u.length by omega,
    show t+29*h+1005*u.length=t+1005*u.length+29*h by omega] at f
  rw [(span u).1,show n+715*(2*u.length)=n+1430*u.length by omega] at g
  exact outputs (by omega) g.1 f

def load (w v : List Bool) := board true (w++pairs v)
def base (w : List Bool) := 6+488*w.length

theorem input (w v : List Bool) :
    Arrival (load w v) (port w) (offset w) (base w+29*w.count true) ∧
    Packed (load w v) (port w) (offset w) (pairs v) := by
  obtain ⟨a,c⟩ := (ready true (w++pairs v)).release
  have h : Arrival (load w v) 2 23 6 := ⟨by decide,a,c⟩
  have d := h.through (u:=w) (v:=pairs v) (by decide) (placed true _)
  rw [cost,←Nat.add_assoc] at d
  exact d

theorem execute (w u : List Bool) (b : Bool) (v : List Bool) :
    Gates (load w (u++b::v)) (base w+1005*u.length) (port w+1430*u.length)
      (w.count true) b :=
  stream u (by unfold port;omega) (input w _).1 (input w _).2

theorem result (w v : List Bool) :
    Arrival (load w v) (port w+1430*v.length) (offset w+10*v.length)
      (base w+1005*v.length+29*w.count true) := by
  obtain ⟨a,s⟩ := input w v
  have d := a.through (u:=pairs v) (v:=[]) (by unfold port;omega) (by rwa [List.append_nil])
  rw [(span v).1,(span v).2,
    show port w+715*(2*v.length)=port w+1430*v.length by omega,
    show offset w+5*(2*v.length)=offset w+10*v.length by omega,
    show base w+29*w.count true+1005*v.length=base w+1005*v.length+29*w.count true by omega] at d
  exact d.1

end Rule30.LampStop.Carrier29.Fan
