import Rule30.GridRevisitMajorityHigherShiftStoreTurnLoad

/-!
An exit at the end of any finite number of increments exports
the current high digit to an arbitrary subsequent program. Only
this one bit is retained by the exit.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt)
open Fan (Data Loaded feed evolve Supply prepend across)
open LampStop.Borrow (Reads)
open Word (Line)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option Elab.async false

def project := Register.pulses "32202320103"
def front := LampStop.Borrow.Plate.word 4 36
def port (f : Tape) := prepend project (across front f)
def cycles : Nat → Tape → Tape
  | 0,f => f
  | k+1,f => stage (cycles k f)

def route (a b : Bool) (k : Nat) (f : Tape) := program a b (cycles k (port f))
def out (a b c : Bool) (k : Nat) := (number a (signed a b c)+k).testBit 1
def duration (k : Nat) := 36+13*k
def distance (k : Nat) := 28+9*k

theorem lengths : project.length=11 ∧ front.length=4 := by decide +kernel
theorem extracted : ∀a b : Bool,
    let z := feed (pair a b) project
    10≤z.width ∧
    (∀i : Fin 8,z.bits.testBit (7-i.val)=(36:Nat).testBit i.val) ∧
      LampStop.Borrow.finish (z.bits.testBit 8,z.bits.testBit 9) front=(false,b) := by decide +kernel

variable {x : Row} {p : Int} {a b c : Bool} {f : Tape} {k : Nat}

theorem State.high (h : State x p a b (port f)) :
    Line (run x 15) (p-7) (false,b) f := by
  have u : Supply x p project (across front f) := h.stock
  have y := evolve h.data u.first
  have g := u.later
  rw [lengths.1,show (↑(11:Nat):Int)=11 by rfl] at y g
  have l : 10≤(feed (pair a b) project).width := (extracted a b).1
  have d : LampStop.Borrow.Plate.Band (run x 11) (p-3) 4 36 := by
    intro i e
    rw [LampStop.Borrow.Plate.cell,show p-3-1-↑i=p-11+↑(7-i:Nat) by omega,y _ (by omega)]
    exact (extracted a b).2.1 ⟨i,e⟩
  have j : Reads (run x 11) (p-11+2*↑front.length-1) 0 front := by
    rw [lengths.2,show p-11+2*↑(4:Nat)=p-3 by omega];exact d.read
  have z := Fan.hand j g
  rw [lengths.2,show p-11+2*↑(4:Nat)=p-3 by omega] at z
  let r := (feed (pair a b) project).bits
  have v : (run x 11 (p-3),run x 11 (p-3+1))=(r.testBit 8,r.testBit 9) := by
    rw [show p-3+1=p-11+↑(9:Nat) by omega,show p-3=p-11+↑(8:Nat) by omega,
      y 9 (by omega),y 8 (by omega)]
  have w := z.pass v
  unfold r at w
  rw [lengths.2,←run_add,show p-3-↑(4:Nat)=p-7 by omega,(extracted a b).2.2] at w
  exact w

theorem State.roll (h : State x p a b (cycles k f)) :
    State (run x (13*k)) (p-9*k)
      ((number a b+k).testBit 0) ((number a b+k).testBit 1) f := by
  induction k generalizing x p a b with
  | zero =>
    have e : ∀u v : Bool,(number u v).testBit 0=u ∧ (number u v).testBit 1=v := by decide +kernel
    simpa [run,cycles,(e a b).1,(e a b).2] using h
  | succ k ih =>
    rw [cycles] at h
    have d := ih h.advance
    have e : ∀u v : Bool,number (!u) (v ^^ u)=(number u v+1)%4 := by decide +kernel
    have j : ∀n : Nat,((n%4+k).testBit 0=(n+k).testBit 0) ∧
        ((n%4+k).testBit 1=(n+k).testBit 1) := by
      intro n
      simp only [Nat.testBit_succ,Nat.testBit_zero]
      apply And.intro <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
    rw [←run_add,show 13+13*k=13*(k+1) by omega,show p-9-9*k=p-9*↑(k+1:Nat) by omega,
      e,(j _).1,(j _).2,show number a b+1+k=number a b+(k+1) by omega] at d
    exact d

theorem deliver (h : Line x p (false,c) (route a b k f)) :
    Line (run x (duration k)) (p-↑(distance k)) (false,out a b c k) f := by
  have v := (State.roll (k:=k) (f:=port f) (execute h)).high
  rw [←run_add,←run_add,show 21+(13*k+15)=duration k by unfold duration;omega,
    show p-21-9*k-7=p-↑(distance k) by unfold distance;omega] at v
  exact v

theorem highChange (a b d : Bool) (k : Nat) :
    (number a (b ^^ d)+k).testBit 1=((number a b+k).testBit 1 ^^ d) := by
  cases a <;> cases b <;> cases d <;> simp [number,Nat.testBit_succ,Nat.testBit_zero]
    <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem compare (h : Line x p (false,c) (route a b k f)) :
    Line (run (toggle (run x 15) (p-11)) (21+13*k))
      (p-↑(distance k)) (false,out a b c k ^^ a) f := by
  have u := (State.roll (k:=k) (f:=port f) (diagnostic h).2).high
  rw [←run_add,←run_add,show 6+(13*k+15)=21+13*k by omega,
    show p-21-9*k-7=p-↑(distance k) by unfold distance;omega,highChange] at u
  exact u

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
