import Rule30.CopperGuardPrompt

/-!
A probe at a genuine launch is a single physical cell. Its calibration
depends on the table and the index, never on the current tape or input.
-/
namespace Rule30.Copper.GuardPrompt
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

variable {p : Program} {w : Word} {j : Nat}

def ray (p : Program) (j : Nat) := (master p).tap (j+1)
def basis (p : Program) (j : Nat) := (master p).row (2^j) (ray p j)
def site (p : Program) (r j t : Nat) := ray p j+↑t+↑(distance p r)
def High (p : Program) (r j t : Nat) (x : Row) :=
  run x t (site p r j t)=basis p j

theorem atLaunch (r : Nat) (h : live p w j) :
    rowAt p w r j=(master p).row (age j (state p w j).tape) := by
  have e : (current p w).E=age 0 w := rfl
  have a := (Queue.Binary.reaches e h).2.1
  rw [actual,←a,e,current,Queue.Flare.Focus.aged]

theorem rawHead (p : Program) (j : Nat) (b : Bool) (u : Word) :
    (master p).row (age j (b::u)) (ray p j)=basis p j ↔ b=true := by
  have e : age j (b::u)=2^j+2^(j+1)*(body (b::u)+2) := by
    rw [age,Nat.pow_succ,Nat.mul_assoc,show 2*(body (b::u)+2)=2*body (b::u)+4 by omega,
      show 2*body (b::u)+5=2*body (b::u)+4+1 by omega,
      Nat.mul_succ,Nat.add_comm]
  rw [basis,ray,e,Clock.stride]
  cases b <;> simp [Queue.Binary.body] <;> omega

theorem bit (r : Nat) (h : live p w (j+1)) :
    High p r j (tick p w j) (origin p w r) ↔ (state p w j).tape.head?=some true := by
  have a : live p w j := fun i g => h i (by omega)
  have v : (state p w j).tape≠[] := h j (by omega)
  rw [High,site,←physical,atLaunch r a]
  cases e : (state p w j).tape with
  | nil => exact False.elim (v e)
  | cons b u => rw [rawHead,List.head?_cons,Option.some.injEq]

open Track.Fixed (source)

theorem light (x y : Nat) (a : active x y (j+1)) :
    High source (reference y) j (atTime x y j) (row x y) ↔
      (queue x y j).tape.head?=some true := by
  rw [loaded_row]
  exact bit _ a

end Rule30.Copper.GuardPrompt
