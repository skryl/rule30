import Rule30.QueueDialPorticoRace

/-! On first recognition a single untested cell at the western boundary gives the result. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
local notation "flow" => HiddenTile.Ivy.Fifo.line
open Flare (bit)
set_option maxRecDepth 3600
set_option maxHeartbeats 230000
set_option Elab.async false
local notation "meter" => Bearing.clock
local notation "bed" => Bearing.seed


variable (p : CTS.Program) (w : Word) (n : Nat)

def stopped (x : Row) (t : Nat) :=
  matchWord p w n (frame x t)=true ∧
  ∀s<t,matchWord p w n (frame x s)=false

def signal (x : Row) :=
  ∃t,stopped p w n x t ∧ hot p w n (frame x t)=true

theorem exactTime (t : Nat) :
    stopped p w n (opening p w n) t ↔ t=delay p w n :=
  ⟨chosen p w n,fun e => e.symm ▸ earliest p w n⟩

theorem sense :
    hot p w n (rest p w n (delay p w n))=true ↔ turns p w n%2=0 := by
  have e := (unit p w).stride 0 (sizeAt p w n) (turns p w n)
  rw [Nat.zero_add,(unit p w).zero,clockEq] at e
  rw [hot,sourceAt,timing,key,e]
  by_cases f : turns p w n%2=1
  · rw [decide_eq_true f]
    cases (unit p w).x ((unit p w).tap (sizeAt p w n)) <;> simp <;> omega
  rw [decide_eq_false f,Bool.xor_false];simp;omega

theorem result (live : flow p w n≠[]) :
    signal p w n (opening p w n) ↔ (flow p w n).head?=some true := by
  have z : signal p w n (opening p w n) ↔ hot p w n (rest p w n (delay p w n))=true := by
    constructor
    · rintro ⟨t,h,f⟩
      rw [(exactTime p w n t).mp h] at f
      exact f
    exact fun g => ⟨_,earliest p w n,g⟩
  rw [z,sense,turns]
  cases h : flow p w n with
  | nil => exact False.elim (live h)
  | cons b v => rw [body];cases b <;> simp <;> omega

theorem interior (live : flow p w n≠[]) :
    0<delay p w n ∧ instant p w n+delay p w n<instant p w (n+1) := by
  obtain ⟨b,v,g⟩ : ∃b v,flow p w n=b::v := by
    cases e : flow p w n with
    | nil => exact False.elim (live e)
    | cons b v => exact ⟨b,v,rfl⟩
  have r := Nat.mul_le_mul_left (meter p w).P (margin p w n b v g)
  rw [Nat.mul_add,←C] at r
  have u := positive p w n
  unfold instant;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Portico
