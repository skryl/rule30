import Rule30.LampStopCarrier29Board

/-! The first deviation is exact at every successive port, or the clock continues forever. -/
namespace Rule30.LampStop.Carrier29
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

def Quiet (x : Row) (n p : Nat) := ∀t,trit x n t=clock (p+t)
structure Arrival (x : Row) (n p t : Nat) : Prop where
  aligned : (p+t)%29=0
  prior : ∀r<t,trit x n r=clock (p+r)
  active : Shows (frame x t) n pulse

variable {x : Row} {n p t r : Nat} {b : Bool} {u v : List Bool}

theorem Slot.idle (s : Slot x n b p) (h : ∀i<r,trit x n i=clock (p+i)) :
    trit x (n+715) r=clock (p+5+r) := by
  have a := quiet (w:=[b]) ⟨s,trivial⟩ h
  obtain ⟨d,_⟩ := a
  have f := d.out
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+r+5=p+5+r by omega] at f
  exact f

theorem Arrival.packed (h : Arrival x n p t) (d : Packed x n p v) :
    Packed (frame x t) n 0 v := period (quiet d h.prior) h.aligned

theorem Arrival.next (h : Arrival x n p t) (hn : 2≤n) (s : Slot x n b p) :
    Arrival x (n+715) (p+5) (t+charge b) := by
  have f := h.packed (v:=[b]) ⟨s,trivial⟩
  obtain ⟨g,_⟩ := f
  have z := transmit hn h.active g
  have a := h.aligned
  constructor
  · cases b <;> simp [charge] <;> omega
  · intro r hr
    by_cases q : r<t
    · exact s.idle (fun i l => h.prior _ (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt q)
    have e := visible z (r:=k) (by omega)
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
    exact e.trans (clock_congr (by omega))
  rw [Ruler.add]
  exact launched z

theorem Arrival.through (h : Arrival x n p t) (hn : 2≤n) (g : Packed x n p (u++v)) :
    Arrival x (n+715*u.length) (p+5*u.length) (t+cost u) ∧
    Packed x (n+715*u.length) (p+5*u.length) v := by
  induction u generalizing n p t with
  | nil => simpa [cost] using And.intro h g
  | cons b u ih =>
    rw [List.cons_append] at g
    obtain ⟨f,d⟩ := g
    rw [List.length_cons,cons,←Nat.add_assoc,
      show n+715*(u.length+1)=n+715+715*u.length by omega,
      show p+5*(u.length+1)=p+5+5*u.length by omega]
    exact ih (h.next hn f) (by omega) d

theorem Quiet.through (h : Quiet x n p) (g : Packed x n p (u++v)) :
    Quiet x (n+715*u.length) (p+5*u.length) := by
  induction u generalizing n p with
  | nil => simpa
  | cons b u ih =>
    rw [List.cons_append] at g
    obtain ⟨f,d⟩ := g
    rw [List.length_cons,show n+715*(u.length+1)=n+715+715*u.length by omega,
      show p+5*(u.length+1)=p+5+5*u.length by omega]
    exact ih (fun r => f.idle (fun i _ => h i)) d

theorem Arrival.first (h : Arrival x n p t) :
    trit x n t=hot ∧ trit x n t≠clock (p+t) ∧ ∀r<t,trit x n r=clock (p+r) := by
  have a := h.active 0 (by decide)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at a
  change trit x n t=hot at a
  rw [a,clock_congr (u:=0) h.aligned]
  exact ⟨rfl,by decide,h.prior⟩

def port (w : List Bool) := 2+715*w.length
def offset (w : List Bool) := 23+5*w.length
def date (w : List Bool) := 6+cost w

theorem silent (u v : List Bool) : Quiet (board false (u++v)) (port u) (offset u) :=
  Quiet.through (ready false _).forever (placed false _)

theorem visit (u v : List Bool) : Arrival (board true (u++v)) (port u) (offset u) (date u) ∧
    Packed (frame (board true (u++v)) (date u)) (port u) 0 v := by
  obtain ⟨a,c⟩ := (ready true (u++v)).release
  have h : Arrival (board true (u++v)) 2 23 6 := ⟨by decide,a,c⟩
  obtain ⟨m,d⟩ := h.through (by decide) (placed true _)
  exact ⟨m,m.packed d⟩

end Rule30.LampStop.Carrier29
