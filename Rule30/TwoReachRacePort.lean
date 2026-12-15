import Rule30.TwoReachRaceFive
import Rule30.DoubleRelayGuard
import Rule30.TwoFiveVelocityEdit

/-!
A packet in state 0 or 2 has its truth value at bit 2. Two extra
zeros and three ticks turn that bit into the complemented input of
a subtraction. Changing the bit alone also works, without altering
the guard or any of the remaining tape.
-/
namespace Rule30.Two.Reach.Race.Port
open Feedback.Five (State packet Held)
open Feedback.Five.Guarded (after)
open Rotor.Front (shift)
open Routing Routing.Op Packet Plan.Packed
open Recurrent (toggle changed toggle_one)

def reader : Routing.Op := ⟨3,4,8,2⟩
def boundary (y : Row) : Row := fun i => reader.load y (i-2)
def probe (x : Row) (e : Bool) := if e then toggle x 2 else x
def exit (x : Row) (e : Bool) := after (probe x e) 3 2

private theorem safe : reader.Safe := by
  refine ⟨by decide,by decide,?_⟩
  decide +kernel

variable {x y : Row} {b : Bool}

theorem single (x : Row) (i : Int) : probe x true i≠probe x false i ↔ i=2 :=
  toggle_one x 2 i

theorem signal (h : Held x (boundary y) (Feedback.Five.OutPort.encode b)) : x 2=b := by
  have a := (h.data 2 (by decide)).symm
  exact a.trans (by cases b <;> decide)

private theorem payload (h : Held x (boundary y) (Feedback.Five.OutPort.encode b)) (e : Bool) :
    Has (probe x e) 0 8 (packet (Feedback.Five.OutPort.encode b) ^^^ if e then 4 else 0) := by
  cases e with
  | false => simp [probe,h.data]
  | true => exact changed h.data 2

private theorem opening (h : Held x (boundary y) (Feedback.Five.OutPort.encode b)) (e : Bool) :
    LeftEq (shift (probe x e) 2) (reader.load y) := by
  intro i hi
  by_cases a : i+2<0
  · rw [shift,show probe x e (i+2)=x (i+2) by cases e <;> simp [probe,toggle,show i+2≠2 by omega],
      h.base _ a,boundary,Int.add_sub_cancel]
  have p := (ready safe y).1
  have d := payload h e
  have j : i= -2 ∨ i= -1 := by omega
  rcases j with rfl|rfl
  · exact (d 0 (by decide)).symm.trans ((by cases b <;> cases e <;> decide :
      (packet (Feedback.Five.OutPort.encode b) ^^^ if e then 4 else 0).testBit 0=reader.bits.testBit 2).trans
        (p 2 (by decide)))
  exact (d 1 (by decide)).symm.trans ((by cases b <;> cases e <;> decide :
    (packet (Feedback.Five.OutPort.encode b) ^^^ if e then 4 else 0).testBit 1=reader.bits.testBit 3).trans
      (p 3 (by decide)))

theorem transmit (h : Held x (boundary y) (Feedback.Five.OutPort.encode b)) (e : Bool) :
    LeftEq (exit x e) y ∧ exit x e 0=(!(b ^^ e)) ∧ exit x e 1=true := by
  obtain ⟨p,u⟩ := readied safe (opening h e)
  have f : Has (probe x e) (-2) 2 0 := by
    intro i hi
    have j : i=0 ∨ i=1 := by omega
    rcases j with rfl|rfl
    · exact p 0 (by decide)
    exact p 1 (by decide)
  have a := f.append (m:=8) (b:=packet (Feedback.Five.OutPort.encode b) ^^^ if e then 4 else 0) (payload h e)
  have d := a.after (m:=2) 3 (by decide)
  have g : let z := evolve (join 1 2 0 (packet (Feedback.Five.OutPort.encode b) ^^^ if e then 4 else 0)) 3
           z.testBit 0=(!(b ^^ e)) ∧ z.testBit 1=true := by
    cases b <;> cases e <;> decide +kernel
  refine ⟨?_,(d 0 (by decide)).symm.trans g.1,(d 1 (by decide)).symm.trans g.2⟩
  intro i hi
  have v := u i hi
  change run (shift (probe x e) 2) 3 (i+3-4)=y i at v
  rw [show shift (probe x e) 2=(fun j => probe x e (j- -2)) by funext j;congr,
    Recurrent.translate] at v
  rw [exit,after,shift,Ruler.frame,show i+ -↑(2:Nat)+↑(3:Nat)=i+3-4- -2 by omega,v]

theorem preserve {n : Nat} (a : Pins x n y) : Pins (boundary x) (2+n) (boundary y) :=
  fun i lo hi => Routing.Op.preserve safe a (i-2)
    (by change -(↑(4+n:Nat):Int)≤_;omega) (by omega)

end Rule30.Two.Reach.Race.Port
