import Rule30.WatchHeadCanalMeterThirteenCycleSlots

/-! A stationary two-slot sender with two different autonomous
first-empty dates and two continuing inputs at the same length.
The program is 0,1,01 on a1b0. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
open Two (Data)
open Compass.Pulse (Word)
open Flare.Focus.Path (state plus)

def input (p : Data) : Word := [p.1,true,p.2,false]
def current (p : Data) := state Cycle.program (input p)
def halt (p : Data) := Halts CTS.next CTS.halted (CTS.initial Cycle.program (input p))
def stop (a : Bool) : Nat := if a then 14 else 11
def bell (a : Bool) : Nat := if a then 34 else 21
def Covers (p : Data) (k : Nat) := k≤stop p.1 ∨ p.2=false

def time (k : Nat) := match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => k
  | 6 => 13
  | 7 => 14
  | 8 => 16
  | 9 => 19
  | 10 => 20
  | _ => Cycle.time k

theorem clock (k : Nat) : time k<time (k+1) := by
  by_cases h : k<11
  · have g : ∀i : Fin 11,time i.val<time (i.val+1) := by decide +kernel
    exact g ⟨k,h⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  rw [Nat.add_comm 11]
  exact Cycle.increasing _

theorem atBell (a : Bool) : time (stop a)=bell a := by cases a <;> rfl

theorem continuing (a : Bool) (k : Nat) (l : 11≤k) :
    current (a,false) k=Cycle.current (false,false) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [current,Cycle.current,state,state,plus,plus]
  cases a <;> rfl

theorem late (k : Nat) (l : 11≤k) :
    current (true,true) k=Cycle.current (true,true) (k-3) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show 11+j-3=8+j by omega,current,Cycle.current,state,state,plus,plus]
  rfl

theorem early (p : Data) (k : Nat) (l : k<stop p.1) :
    ¬CTS.halted (current p k) := by
  have c : ∀a b : Bool,∀i : Fin (stop a),(current (a,b) i.val).tape≠[] :=
    by decide +kernel
  exact c p.1 p.2 ⟨_,l⟩

theorem endless (a : Bool) (k : Nat) : ¬CTS.halted (current (a,false) k) := by
  by_cases h : k<11
  · exact early _ _ (by cases a <;> simp [stop] <;> omega)
  rw [continuing _ _ (by omega)]
  exact Cycle.endless (by decide) k

theorem first (a : Bool) : FirstAt (fun k => CTS.halted (current (a,true) k)) (stop a) :=
  ⟨by cases a <;> rfl,early (a,true)⟩

theorem outcome (p : Data) : halt p ↔ p.2=true := by
  rcases p with ⟨a,b⟩
  cases b
  · exact iff_of_false (fun ⟨k,h⟩ => endless _ k h) Bool.false_ne_true
  exact iff_of_true ⟨_,(first a).1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Split
