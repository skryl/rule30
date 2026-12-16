import Rule30.CopperGuardLockOffset

/-!
At the physical pop, every ray to the east of the raw head
is back at the initial clock. In a bounded number of ordinary
ticks the eastern neighbor must be low. This calculation uses
only the western profile of the reference, not a detector date.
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

open Queue.Flare (bit)
variable {p : Program} {w v : Word} {j : Nat}

def start (p : Program) (w : Word) (j : Nat) := tick p w j+scale p*2^j

theorem date (h : live p w j) (e : (state p w j).tape=true::v) :
    distance p (age 0 w)+start p w j=scale p*(0+2^(j+1)*(2*body v+5)) := by
  have d : (current p w).E=age 0 w := rfl
  have y := (Queue.Binary.reaches d h).2.1
  rw [d,e] at y
  rw [start,tick,distance,distance,←Nat.add_assoc,←Nat.mul_add,y,←Nat.mul_add,
      age,Queue.Binary.body,Nat.pow_succ,Nat.zero_add,Nat.mul_assoc (2^j) 2,
      ←Nat.mul_succ]
  congr 2
  simp [Bool.toNat]
  omega

theorem clear (h : live p w j) (e : (state p w j).tape=true::v) :
    ∀z≥ray p j+1,frame (stock p) (distance p (age 0 w)+start p w j) z=stock p z := by
  intro z m
  rw [date h e]
  change (master p).row (0+2^(j+1)*(2*body v+5)) z=stock p z
  rw [Clock.periodic _ _ _ _ _ (show (master p).tap (j+1)<z by unfold GuardPrompt.ray at m;omega),
    Clock.zero]
  rfl

def lowAt (p : Program) (j : Nat) := ((118*(3-(13+ray p j)))%143).toNat

theorem small (p : Program) (j : Nat) : lowAt p j<143 := by unfold lowAt;omega

theorem zero (p : Program) (j : Nat) (g : 170≤rank j) :
    frame (stock p) (lowAt p j) (ray p j+1)=false := by
  have u := small p j
  have b := GuardChime.west p (rank j)
  rw [←GuardPier.sameTap] at b
  obtain ⟨a,f⟩ := clean p
  rw [frame,(a.protected f _).1 _ (by unfold Queue.Flare.gate;omega)]
  apply Eq.trans (b:=Queue.Flare.bit 3) _ (by decide +kernel)
  apply same
  unfold Queue.Flare.gate lowAt
  omega

theorem low (h : live p w j) (e : (state p w j).tape=true::v)
    (g : 170≤rank j) (i : Int) :
    run (GuardPier.load p (age 0 w) i) (start p w j+lowAt p j)
      (place p w i (start p w j+lowAt p j) (ray p j)+1)=false := by
  have b := Ruler.same (clear h e) (lowAt p j) _ (Int.le_refl _)
  rw [zero _ _ g,←Ruler.add,frame] at b
  rw [GuardPier.column,place,GuardPier.drift]
  rw [←Nat.add_assoc]
  apply Eq.trans _ b
  congr 1
  omega

end Rule30.Copper.GuardLock
