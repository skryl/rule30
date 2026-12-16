import Rule30.CopperGuardLockClear

/-!
The diagnostic opportunity belongs to the actual writing command.
The next launch really appends a nonempty word. The perturbation
therefore happens strictly before this launch and follows the
original high on the same rightgoing ray.
-/
namespace Rule30.Copper.GuardLock
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)
open GuardPier (Alarm FirstAlarm alert strip span pin place rank endAt post)

variable {p : Program} {w v : Word} {j : Nat}

structure Write (p : Program) (w : Word) (j : Nat) : Prop where
  active : live p w (j+1)
  grows : ∃v u : Word,u≠[] ∧ (state p w j).tape=true::v ∧
    (state p w (j+1)).tape=v++u

theorem Write.room (h : Write p w j) : start p w j+143<tick p w (j+1) := by
  obtain ⟨v,u,f,e,a⟩ := h.grows
  have t := date (show live p w j from fun i l => h.active i (by omega)) e
  have r : (current p w).E=age 0 w := rfl
  have y := (Queue.Binary.reaches r h.active).2.1
  rw [r,a] at y
  have b : 0<body u := by cases u with
    | nil => contradiction
    | cons u s => rw [Queue.Binary.body];omega
  have c : 0<2^v.length*body u := Nat.mul_pos (Nat.two_pow_pos _) b
  have d : 0+2^(j+1)*(2*body v+5)<age (j+1) (v++u) := by
    rw [Nat.zero_add,age,Queue.Binary.appended]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have g := Nat.mul_le_mul_left (scale p) d
  rw [Nat.mul_succ,←y,Nat.mul_add (scale p) (age 0 w)] at g
  have z := large p
  unfold GuardChime.width at z
  unfold tick distance at *
  omega

def testTime (p : Program) (w : Word) (j : Nat) := start p w j+lowAt p j

theorem inside (h : Write p w j) {b : Nat} (d : b≤1) :
    tick p w j<testTime p w j+b ∧ testTime p w j+b<tick p w (j+1) := by
  have z := small p j
  have m := h.room
  have g := Nat.mul_pos (speed p) (Nat.two_pow_pos j)
  unfold testTime start at *
  omega

theorem Write.low (h : Write p w j) (g : 170≤rank j) (i : Int) :
    run (GuardPier.load p (age 0 w) i) (testTime p w j)
      (place p w i (testTime p w j) (ray p j)+1)=false := by
  obtain ⟨v,u,_,b,_⟩ := h.grows
  exact GuardLock.low (fun k l => h.active k (by omega)) b g i

end Rule30.Copper.GuardLock
