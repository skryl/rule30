import Rule30.CouplerCorridorLive
import Rule30.CouplerCorridorLamp
import Rule30.ForwardLoomBobbinLogic

/-! Two literal bits feed a five-record Bobbin comparison. Its actual
command 62 distinguishes terminating and recurring executions. -/
namespace Rule30.Coupler.Corridor.Crown
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)

def records (a b : Bool) : Word := [a,a,b,b,true]
def input (a b : Bool) := load (records a b)
def atStep (a b : Bool) (i : Nat) := tape (records a b) i
def expires (a b : Bool) := ∃ i, atStep a b i=[]

private theorem recurs (w : Word) (n p : Nat)
    (a : state source w (n+p)=state source w n) (g : 0<p)
    (h : line source w n≠[]) (t : Nat) : line source w t≠[] := by
  have v (j : Nat) : state source w (n+p*j)=state source w n := by
    induction j with
    | zero => rw [Nat.mul_zero,Nat.add_zero]
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,state,Focus.Path.plus]
      change iterateSource next (state source w (n+p*j)) p=_
      rw [ih,state,←Focus.Path.plus]
      exact a
  intro e
  have l : t≤n+p*t := by have := Nat.le_mul_of_pos_left t g;omega
  have r := ForwardLoom.Bobbin.blank _ t (n+p*t-t) e
  rw [Nat.add_sub_of_le l] at r
  change (state source w (n+p*t)).tape=[] at r
  rw [v] at r
  exact h r

variable (a b : Bool)

theorem exact (t : Nat) : atStep a b t=[] ↔ a≠b ∧ 254+10*a.toNat≤t := by
  cases a <;> cases b
  · exact iff_of_false (recurs (input false false) 53 10 rfl (by decide)
      (by decide +kernel) t) (by simp)
  · simpa [atStep,tape,input, Bool.toNat] using ForwardLoom.Bobbin.Logic.first
      (input false true) (n:=253) (by decide +kernel) rfl t
  · simpa [atStep,tape,input, Bool.toNat] using ForwardLoom.Bobbin.Logic.first
      (input true false) (n:=263) (by decide +kernel) rfl t
  · exact iff_of_false (recurs (input true true) 0 5 rfl (by decide)
      (by decide +kernel) t) (by simp)

theorem answer : expires a b ↔ a≠b :=
  ⟨fun ⟨t,h⟩ => ((exact a b t).mp h).1,
    fun h => ⟨_,(exact a b _).mpr ⟨h,Nat.le_refl _⟩⟩⟩

theorem active : live source (input a b) 63 :=
  fun i l h => by have e := ((exact a b i).mp h).2;omega

theorem writes :
    (atStep a b 62).head?=some (a==b) ∧
    atStep a b 63=(atStep a b 62).tail++(if a=b then ForwardLoom.Bobbin.X else []) := by
  cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem generatedHead : (atStep a b 62).head?=some true ↔ ¬expires a b := by
  rw [answer,(writes a b).1]
  cases a <;> cases b <;> decide

end Rule30.Coupler.Corridor.Crown
