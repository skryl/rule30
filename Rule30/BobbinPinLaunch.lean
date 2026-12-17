import Rule30.BobbinPinSource

/-! The birth date is independent of the waiting bit. The phase-three return dates differ. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pin
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open QueueVeto.Frontier.Dual (Loaded strip)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

variable {w : Word} {i j k m n t : Nat} {a b : Bool}

def returnDate (b : Bool) := if b then 4722432 else 135936
def reduced (b : Bool) := if b then 14 else 18

theorem early (b : Bool) : live true b 4 := by
  intro j l h
  have z := Hinge.blankAt (w:=input true b) (i:=j) h (show j≤3 by omega)
  rw [(firstBirth b).2] at z
  cases z

theorem oneLive (b : Bool) : live true b 1 := fun j l => early b j (by omega)
theorem threeLive (b : Bool) : live true b 3 := fun j l => early b j (by omega)

theorem timing (b : Bool) :
    time true b 1=gate ∧ time true b 3=returnDate b ∧
    gate<returnDate b ∧ returnDate b<due := by
  have e := date _ _ (oneLive b)
  have g := date _ _ (threeLive b)
  rw [(firstBirth b).1] at e
  rw [(firstBirth b).2] at g
  have l : age 0 (input true b)+513=age 1 ([b,false]++P) := by
    cases b <;> decide +kernel
  have m : age 0 (input true b)+(if b then 18447 else 531)=
      age 3 (true::false::false::false::false::(if b then Y else [])) := by
    cases b <;> decide +kernel
  rw [time,time,Nat.add_left_cancel (e.trans l.symm),Nat.add_left_cancel (g.trans m.symm)]
  cases b <;> decide +kernel

theorem birthWord (b : Bool) (i : Nat) (v : Word) :
    Queue.Binary.parse (clock true b) (Queue.Fast.raw source).length
      (view (run (row true b) gate) gate) i v=true ↔ i=1 ∧ v=[b,false]++P := by
  have e := unique _ _ (oneLive b) i v
  rwa [moving,(timing b).1,(firstBirth b).1,eq_comm (a:=1) (b:=i)] at e

theorem coefficient (b : Bool) :
    (walk (bits true b) (1+rate*reduced b)).testBit 0=(!b) := by
  cases b <;> decide +kernel

theorem returns (b : Bool) :
    moving true b 1 pin=b ∧ moving true b 3 pin=(!b) := by
  constructor
  · rw [moving,(timing b).1,physical]
    exact (assembled true b).2
  let n := 513+reduced b
  have f : (clock true b).row n pin=(!b) := by
    change frame (load true b) (rate*(513+reduced b)) pin=_
    rw [Nat.mul_add,show rate*513=openAt+1 by decide,Nat.add_assoc,Ruler.add,prepared]
    exact ((stageTop true b).run _ 0).trans (coefficient b)
  have h : elapsed true b 3=n+2^4*(if b then 1120 else 0) := by
    have u : elapsed true b 3=(if b then 18447 else 531) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<rate by decide)
      have v := (timing b).2.1
      change rate*elapsed true b 3=_ at v
      rw [v];cases b <;> decide
    rw [u];unfold n;cases b <;> decide
  have k := (clock true b).stride n 4 (if b then 1120 else 0)
  rw [tapped,f,show decide ((if b then 1120 else 0)%2=1)=false by cases b <;> decide,
    Bool.xor_false] at k
  rw [seen,h,k]

end Rule30.ForwardLoom.Bobbin.Fifo.Pin
