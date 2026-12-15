import Rule30.CompassBellPortSignal
import Rule30.CompassBellPortQuiet

/-!
The same contact is tested on every tick. There is no mode or
launch bit in this test. At address j the physical prefix returns
precisely at multiples of 416 times 64^j.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)

def Hit (j t : Nat) := 13*size j ∣ t

def alarm (d : Word) (j : Nat) (x : Row) := raw d (6*j) x

theorem period (j : Nat) : 416*2^(6*j)=13*size j := by
  rw [size,unit,←Nat.mul_assoc]

theorem read (d : Word) (j t : Nat) :
    alarm d j (frame (master d) t)=true ↔ Hit j t := by
  rw [alarm,raw_iff,period,Hit]

theorem station (j : Nat) :
    ∃ d, 12≤d ∧ ∀ s t : Nat,
    StationGap.Reads (run (frame Bridge.seed s) t) (↑t-↑(d/2)) d ↔ Hit j (s+t) := by
  obtain ⟨d,l,h⟩ := Bridge.clockless (6*j)
  exact ⟨d,l,fun s t => by rw [h,period,Hit]⟩

variable (p : Target) (j : Nat) (b : Bool) (w : Word)

theorem interval :
    let a := code (armed p j) (some b)-13
    date p j (b::w)%(13*size j)=size j*a ∧ size j*a+pop p j b w≤13*size j := by
  have v := charge p j b w.head?
  dsimp only at v ⊢
  have m : (body p j (b::w)+1)%13=code (armed p j) (some b)-13 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 13∣26),hue,List.head?_cons]
    omega
  refine ⟨?_,?_⟩
  · rw [timed,Nat.mul_comm 13,Nat.mul_mod_mul_left,m]
  rw [pop,←Nat.mul_add,Nat.mul_comm 13]
  exact Nat.mul_le_mul_left _ (by omega)

theorem during {e : Nat} (inside : e<pop p j b w) :
    Hit j (date p j (b::w)+e) ↔ e=0 ∧ Bridge.marked p j (b::w) := by
  obtain ⟨l,u⟩ := interval p j b w
  have v := (charge p j b w.head?).2.2.1
  have pos := positive j
  rw [Hit,Nat.dvd_iff_mod_eq_zero,←Nat.mod_add_mod,l,Nat.mod_eq_of_lt (by omega),
    Nat.add_eq_zero_iff,Nat.mul_eq_zero,←large]
  omega

theorem empty : ¬Hit j (date p j []) := by
  have h := positive j
  rw [Hit,timed,body,Nat.dvd_iff_mod_eq_zero,Nat.mod_eq_of_lt (by omega)]
  omega

theorem first :
    Hit j (date p j w) ↔ Bridge.marked p j w := by
  cases w with
  | nil => simp only [Bridge.marked,List.head?_nil,not_false_eq_true,empty,reduceCtorEq,
      and_false]
  | cons a u => simpa using during p j a u (e:=0) (span p j a u).1

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
