import Rule30.SelectorTable

/-!
The selected bit is a raw cell, with a location and time fixed
by the arity alone. The count has two possible values at the
last boundary and can also drive a subsequent physical instruction.
-/
namespace Rule30.Selector
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Field.Write
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 20000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y s : Tape} {n i j k : Nat} {b c d : Bool}

/-- Output ray and time measured from the row of literal inputs. -/
def boundary (k : Nat) := 168+wires k
def base (k : Nat) := 7+charge k
def launch (k : Nat) := 12*base k-8
def time (k : Nat) := launch k+9

def seed (f : Table k) (z : Address k) (s : Tape) :=
  steps (mount (given f z) (program k) (Repeat.unscan (stack (base k)) s)) 8

theorem port (f : Table k) (z : Address k) (s : Tape) :
    Running (steps (seed f z s) (launch k)) (boundary k) (!f z).toNat true ∧
    drop (steps (seed f z s) (launch k)) (boundary k)=s := by
  obtain ⟨r,t,h,e⟩ := transfer (given f z) (program k) (Repeat.unscan (stack (base k)) s)
  rw [truth,(shape k).2] at t
  have l : r=base k+(!f z).toNat := by
    unfold base
    cases w : f z <;> simp [w] at t ⊢ <;> omega
  rw [l,(shape k).1] at h
  rw [(shape k).1] at e
  have a := h.pulses.split.1
  have d : 8+launch k=12*base k := by unfold launch base;omega
  rw [seed,←steps_add,d,boundary]
  exact ⟨h.delay,by rw [Repeat.before,show trace _ _ _=stack _ from a,e,Repeat.packed]⟩

theorem answer (f : Table k) (z : Address k) (h : s 0=false) :
    steps (seed f z s) (time k) (boundary k)=f z := by
  obtain ⟨q,t⟩ := port f z s
  have b : steps (seed f z s) (launch k) (boundary k)=false := (congrFun t 0).trans h
  rw [time,steps_add,zeroBit q b]
  cases f z <;> decide

/-- Clip the input to the finite interval of rays from zero through the output. -/
def initial (f : Table k) (z : Address k) : Row :=
  row (fun i => if i≤boundary k then seed f z (fun _ => false) i else false)

theorem physical (f : Table k) (z : Address k) :
    run (initial f z) (time k) (↑(time k)-↑(boundary k))=f z := by
  have a := answer (s:=fun _ => false) f z rfl
  unfold initial
  refine Eq.trans ?_ a
  change Machine.sample (row _) _ _=_
  rw [Machine.ordinary]
  exact Machine.Fixed.tickSame (n:=boundary k+1)
    (fun i l => if_pos (by omega)) _ _ (by omega)

theorem finite (f : Table k) (z : Address k) (j : Int)
    (e : j< -↑(boundary k) ∨ 0<j) : initial f z j=false := by
  rw [initial,RingScan.row]
  split
  · rfl
  exact if_neg (by omega)

end Rule30.Selector
