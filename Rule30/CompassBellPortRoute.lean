import Rule30.CompassBellPortDecode
import Rule30.CompassBellPortRide

/-!
Every slot has a strictly positive duration. On the absorbing empty
tape, advance toward the next empty opening. The same raw predicate
is evaluated throughout, including after an empty tape.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

def route (p : Target) (j : Nat) (b : Bool) : Word → Trip
  | [] => ⟨2,126*size j,j,j+1⟩
  | _::w => trip p j b w (emit p j b)

def headOne (w : Word) := decide (w.head?=some true)

def nextWord (p : Target) (j : Nat) : Word → Word
  | [] => []
  | b::w => w++emit p j b

def observe (B : Nat) (x : Row) : Trip :=
  let d := readout B x
  route d.source d.slot (x 11) d.current

variable (p : Target) (j : Nat) (w : Word)

def move := route p j (headOne w) w

theorem live (u : Word) {B : Nat} (h : Span.covers (row p j w u) B) :
    observe B (row p j w u)=move p j w := by
  rw [observe,decoded p j w u h,row,head]
  rfl

theorem heading : (move p j w).head=j := by
  cases w <;> rfl

theorem validTrip : (move p j w).Good := by
  cases w with
  | nil =>
    have h := positive j
    dsimp only [move,route,Trip.Good]
    omega
  | cons b w => exact good p j (headOne (b::w)) w _

theorem duration : 0<(move p j w).stop := by
  obtain ⟨a,b,_⟩ := validTrip p j w
  omega

theorem beginAt : (move p j w).atTick 0=j := by
  rw [(validTrip p j w).starting,heading]

theorem finishAt : (move p j w).atTick (move p j w).stop=j+1 := by
  rw [(validTrip p j w).finished,heading]

theorem one (b : Bool) : headOne (b::w)=b := by cases b <;> rfl

theorem nextDate :
    date p j w+(move p j w).stop=date p (j+1) (nextWord p j w) := by
  cases w with
  | nil =>
    rw [nextWord,timed,timed,body,body,grow]
    change _+126*size j=_
    omega
  | cons b w =>
    rw [move,one,route,nextWord,arrival]

theorem noAlias {i : Nat} (lt : i<(move p j w).stop) :
    Hit ((move p j w).atTick i) (date p j w+i) ↔
      i=0 ∧ Bridge.marked p j w := by
  cases w with
  | cons b w =>
    rw [move,one,route] at lt ⊢
    exact exact p j b w _ lt
  | nil =>
    refine iff_of_false ?_ (by simp [Bridge.marked])
    by_cases first : i=0
    · rw [first,beginAt,Nat.add_zero]
      exact empty p j
    have r := positive j
    change i<126*size j at lt
    have e : (move p j []).atTick i=j+1 := by
      dsimp only [move,route,Trip.atTick]
      omega
    rw [e,timed,body]
    exact small (by omega) (by rw [grow]; omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
