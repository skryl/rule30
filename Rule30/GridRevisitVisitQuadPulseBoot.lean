import Rule30.GridRevisitVisitQuadPulseTransfer
import Rule30.BobbinRelayRailTwentyThreeParallelFieldFixedPort

/-!
Finite input with two ordinary operations plus an arbitrary number of full register returns. Increase the unary train without rewriting the western program. Only ray 9 chooses the incoming marker. The 42-ray active prefix of the program depends only on the initial operands.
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

namespace Quad.Pulse
open Arithmetic (Agree)
open Three (western)
open Ruler (frame)
open Field.Machine (Fixed.supply Fixed.start)
open Twin.Stage

def source (b c : Bool) := Quad.install 0 (!b,c) (!c,c) Odometer.blank
def Role (a : Tape) (b c : Bool) := Low a (repr b c true false)

def rounds (k j : Nat) := 2+lane k (3*j)
def slots (k j : Nat) := 5462+8192*lane k j
def port (k j : Nat) := 16+56*slots k j
def core (k : Nat) (a : Tape) := Rec.concat (program 2 a) k Odometer.blank
def deck (k j : Nat) (a : Tape) (h : Bool) :=
  Field.Machine.Fixed.supply (slots k j) h (core k a)

variable {x a s : Tape} {n k j i d w r : Nat} {h b c f : Bool}

theorem initial (b c : Bool) : State (source b c) 0 (!b,c) (!c,c) :=
  ready _ _ _ _

theorem advances (p : State y 0 (!b,c) (!c,c)) :
    State (frame y 98304) 1 (!b,c) (false,true) ∧
    State (frame y (98304*2)) 2 (b,c) (true,false) := by
  have g : op 0 (!b,c) (!c,c)=(false,true) := by cases b <;> cases c <;> decide
  have u : State (frame y 98304) 1 (!b,c) (false,true) := by rw [←g];exact p.next
  refine ⟨u,?_⟩
  have e : PairRegister.act 1 (!b,c)=(b,c) := by cases b <;> cases c <;> decide
  have t : op 1 (!b,c) (false,true)=(true,false) := by cases b <;> cases c <;> decide
  rw [Nat.mul_two,Ruler.add,←e,←t]
  exact u.next

theorem prepared (g : Role a b c) :
    Agree 42 (program 2 a) (mount (source b c)) := by
  have z : Agree 42 a (fillTrace (sequence 2) (mount (source b c))) := by
    rw [sequence,fill_append,spun (initial b c).pair.clock.east]
    exact fun r l => (g r l).trans ((raw (advances (initial b c)).2 r l).symm)
  have u := Zero.Cycle.undo z (sequence 2)
  rw [Repeat.unpacked] at u
  exact u

theorem number (k j : Nat) : 3*slots k j=count (rounds k j) := by
  unfold slots count rounds lane
  rw [←Nat.mul_assoc (2^k) 3 j,Nat.mul_comm (2^k) 3,Nat.mul_assoc 3]
  omega

theorem launch (k j : Nat) (a : Tape) (h : Bool) :
    Running (deck k j a h) (port k j) (count (rounds k j)) h ∧
    drop (deck k j a h) (port k j)=core k a := by
  rw [←number]
  exact Field.Machine.Fixed.start _ _ _

theorem marker (k j : Nat) (a : Tape) (h : Bool) (i : Nat) :
    deck k j a h i=if i=9 then h else deck k j a false i := by
  have e : ∀u : Fin 16, ∀v : Bool, (Field.head v).testBit u.val=
      if u.val=9 then v else (Field.head false).testBit u.val := by decide +kernel
  unfold deck Field.Machine.Fixed.supply
  by_cases t : i<16
  · rw [Rec.concat,Rec.concat,if_pos t,if_pos t];exact e ⟨i,t⟩ h
  rw [Rec.concat,Rec.concat,if_neg t,if_neg t,if_neg (by omega)]

theorem finite (k j : Nat) (a : Tape) (h : Bool) (i : Nat) :
    deck k j a h (port k j+k+i)=false := by
  rw [Nat.add_assoc]
  change drop (deck k j a h) (port k j) (k+i)=_
  rw [(launch k j a h).2,core,Rec.concat,if_neg (by omega)]
  rfl

theorem inputFixed (k j : Nat) (a : Tape) (h : Bool) :
    Agree k (drop (deck k j a h) (port k j)) (program 2 a) := by
  rw [(launch k j a h).2]
  exact fun _ l => if_pos l

theorem all (g : Role a b c) (l : 42≤k) (j : Nat) (h : Bool) (li : i≤rounds k j) :
    panel (steps (deck k j a h) (date i)) (port k j)
      (frame (source b c) (98304*i)) := by
  apply kept (launch _ _ _ _).1 (initial b c).pair.clock.east _ li
  exact fun r p => (inputFixed _ _ _ _ r (by omega)).trans (prepared g r p)

theorem released (q : Receiver a h d w f s) (r j : Nat) :
    let u := deck (w+r) j a h
    let n := port (w+r) j
    let t := date (rounds (w+r) j)+d
    Running (steps u t) (n+w) 0 f ∧ Agree r (drop (steps u t) (n+w)) s := by
  exact periodic (u:=3*j) (m:=2) q (by unfold port;omega)
    (launch _ _ _ _).1 (inputFixed _ _ _ _)

end Quad.Pulse

end Rule30.Grid.Revisit.Visit
