import Rule30.QueueVetoConvoySaved

/-! Anchoring at nominal zero ages calibrates complete classes
of candidate rows. The head law holds for every candidate tape.
The third-symbol law holds for every continuation of that head
and the blank trailer, regardless of the actual later control. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)

structure Aligned (c : Clock) (w : Slot) : Prop where
  rate : c.P=w.rate
  epoch : c.E=w.c.E
  room : c.E≤2^w.i
  cells : ∀i≥w.j-175,c.x i=w.seed i
  rays : c.tap (w.i+1)=w.r ∧ c.tap (w.i+2)=w.middle ∧ c.tap (w.i+3)=w.l

theorem headAge (i : Nat) (a : Bool) (u : Word) :
    age i (a::u)=age i [false]+2^(i+1)*(a.toNat+2*body u) := by
  rw [age,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
  congr 1
  simp [body,Bool.toNat];omega

theorem vetoAge (i : Nat) (a b : Bool) (u : Word) :
    age i (a::false::b::u)=age i [a,false,false]+2^(i+3)*(b.toNat+2*body u) := by
  rw [age,age,Nat.pow_add,Nat.mul_assoc,←Nat.mul_add]
  congr 1
  simp [body,Bool.toNat];omega

variable {c : Clock} {w : Slot}

theorem budget (h : Aligned c w) (v : Word) : c.E≤age w.i v :=
  Nat.le_trans h.room (Nat.le_mul_of_pos_right _ (by omega))

private theorem distribute (x : Nat) {k t : Nat} (h : t≤k) : k+x-t=k-t+x := by omega

theorem Aligned.head (h : Aligned c w) (a : Bool) (u : Word) :
    c.row (age w.i (a::u)-c.E) (c.tap (w.i+1))=a := by
  have e : c.row (age w.i [false]-c.E) (c.tap (w.i+1))=false := by
    have d := w.distances
    rw [Clock.row,h.rate,h.epoch,h.rays.1,Ruler.same h.cells _ _ (by omega)]
    exact w.firstLow
  rw [headAge,distribute _ (budget h [false]),c.stride,e]
  cases a <;> simp [Bool.toNat] <;> omega

theorem Aligned.third (h : Aligned c w) (b : Bool) (u : Word) :
    c.row (age w.i (w.a::false::b::u)-c.E) (c.tap (w.i+3))=b := by
  have e : c.row (age w.i [w.a,false,false]-c.E) (c.tap (w.i+3))=false := by
    have d := w.distances
    rw [Clock.row,h.rate,h.epoch,h.rays.2.2,Ruler.same h.cells _ _ (by omega)]
    exact w.thirdLow
  rw [vetoAge,distribute _ (budget h [w.a,false,false]),c.stride,e]
  cases b <;> simp [Bool.toNat] <;> omega

theorem Aligned.read (h : Aligned c w) (a b : Bool) (u : Word)
    (t : w.t=c.P*(age w.i (a::false::b::u)-c.E)) : w.a=a ∧ w.b=b := by
  have d := w.distances
  have m := h.head a (false::b::u)
  rw [Clock.row,←t,h.rays.1,Ruler.same h.cells _ _ (by omega),w.path.head] at m
  refine ⟨m,?_⟩
  have g := h.third b u
  rw [m,Clock.row,←t,h.rays.2.2,Ruler.same h.cells _ _ (by omega)] at g
  exact w.path.next.symm.trans g

end Rule30.QueueVeto.Convoy
