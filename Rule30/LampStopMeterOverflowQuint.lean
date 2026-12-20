import Rule30.LampStopMeterOverflowPort
import Rule30.LampStopQuintMergeRun

/-!
A physical single-bit input for the five-state Quint register. An
alternative header for state zero applies the usual ten-tick drive
while differing from the standard state-four header at the rightmost
cell alone. Thus the output of the three-bit machine can select
either initial state without any copy of that output in the program.
-/
namespace Rule30.LampStop.Quint.Pin
open Borrow.Toggle (Word)
open HiddenTile (Strip)
set_option maxHeartbeats 18000000
set_option maxRecDepth 9000
set_option Elab.async false

def index (b : Bool) : State := if b then 4 else 0
def header (b : Bool) : Word :=
  if b then initial 4 else ⟨0x262,0xcc0ce⟩

theorem same (b : Bool) : (header b).clock=(initial (index b)).clock := by
  cases b <;> rfl

theorem checked (b : Bool) : Good (header b) := by
  cases b
  · exact Verify.valid (by decide +kernel)
  exact valid 4

def prepare (z : Row) (j : Int) (v : List Merge.Op) : Row := fun i =>
  if i<j-13 then Merge.supply z j v i else (header false).bits.testBit (i-(j-13)).toNat

def Inlet (x : Row) (j : Int) (y : Row) (b : Bool) :=
  x j=b ∧ ∀i<j,x i=y i

variable {x z : Row} {j : Int} {v : List Merge.Op} {a : Merge.Op} {b : Bool}

theorem headed (h : Inlet x j (prepare z j v) b) :
    Strip x (j-13) 14 (header b).bits := by
  intro i l
  by_cases p : i=13
  · subst i
    rw [show j-13+↑(13:Nat)=j by omega,h.1]
    cases b <;> decide
  rw [h.2 _ (by omega),prepare,if_neg (by omega),show (j-13+↑i-(j-13):Int).toNat=i by omega]
  have g : ∀q : Bool,∀r : Fin 13,
      (header false).bits.testBit r=(header q).bits.testBit r := by decide +kernel
  exact g b ⟨i,by omega⟩

theorem launch (h : Inlet x j (prepare z j (a::v)) b) :
    Fits (run x 30) (j-12) (Merge.load z (j-12) v (a.apply (index b))) := by
  let s := index b
  let y := Merge.supply z (j-12) v
  let w := plant (j-4) (Merge.first a s)
    (plant (j-8) (Merge.second a s) (face (j-12) (a.apply s) y))
  have r : Fits x j (plant j (header b) w) := by
    intro i l
    by_cases u : i<j-13
    · rw [h.2 _ (by omega),prepare,if_pos u,Merge.supply,Merge.same j a s _ i u,
        Merge.bundle,plant,if_pos u,plant,if_pos u,same]
    rw [plant,if_neg u,if_pos l,←headed h _ (by omega),
      show j-13+↑(i-(j-13)).toNat=i by omega]
  have q := step r (checked b)
  unfold w at q
  have g := step q (Merge.first_valid _ _)
  rw [show j-4-4=j-8 by omega] at g
  have p := step g (Merge.second_valid _ _)
  rw [←run_add,←run_add,show j-8-4=j-12 by omega] at p
  exact p

theorem execute (h : Inlet x j (prepare z j v) b) (l : v≠[]) :
    Fits (run x (30*v.length)) (j-12*↑v.length)
      (face (j-12*↑v.length) (Merge.eval v (index b)) z) := by
  cases v with
  | nil => contradiction
  | cons a v =>
    have q := launch h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,Merge.eval,
      show j-12*↑(v.length+1:Nat)=j-12-12*↑v.length by omega]
    have f := Merge.travel (v:=v) (w:=[]) (j:=j-12) (z:=z) (s:=a.apply (index b)) (x:=run x 30) (by rw [List.append_nil];exact q)
    exact f

def route : List Merge.Op := [.perm .q,.perm .q,.perm .p]

theorem convert (h : Inlet x j (prepare z j route) b) :
    Fits (run x 90) (j-36) (face (j-36) (branch b) z) := by
  have e := execute h (by decide)
  rw [show Merge.eval route (index b)=branch b by cases b <;> rfl] at e
  exact e

end Rule30.LampStop.Quint.Pin
