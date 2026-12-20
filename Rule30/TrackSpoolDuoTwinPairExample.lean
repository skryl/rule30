import Rule30.TrackSpoolDuoTwinPairBell

/-! Two consecutive decrements distinguish one from every larger
positive input. The first decision is identical for all of them.
Inert positions equalize lengths and detector dates. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair.Example
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 450000

def program : Program (Fin 4) := fun q =>
  if q=0 then .decX 1 2 else if q=1 then .decX 2 3 else if q=2 then .incX 2 else .halt
def start (x y : Nat) : Two.Config (Fin 4) := ⟨0,x,y⟩
def bank (x y m : Nat) :=
  Twin.initial (start x y) ++ List.replicate (m-(2^x+2^y)) none
def row (x y m : Nat) := board program 0 (bank x y m) (bank x y m)

theorem fit (x y m : Nat) : Twin.Fit (start x y) (bank x y m) := by
  have idle (d : Bool) (k : Nat) : Twin.size d (List.replicate k none)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,Twin.size_cons,ih];rfl
  intro d
  rw [bank,Twin.size_append,idle,Nat.add_zero,Twin.initial,Twin.size_append,
    Twin.size_repeat,Twin.size_repeat]
  cases d <;> simp [Twin.value]

theorem length {x y m : Nat} (h : 2^x+2^y≤m) : (bank x y m).length=m := by
  simp [bank,Twin.initial,start]
  omega

theorem live (x y : Nat) : ¬Two.stopped program (start x y) := by
  change Two.Instr.decX (1:Fin 4) 2≠.halt
  decide

theorem route (x y : Nat) :
    Two.step program (Two.step program (start x y))=
      if x=1 then ⟨3,0,y⟩ else ⟨2,if x=0 then 1 else x-2,y⟩ := by
  cases x with
  | zero => rfl
  | succ x => cases x <;> rfl

theorem stops (x y : Nat) :
    Two.stopped program (Two.step program (Two.step program (start x y))) ↔ x=1 := by
  rw [route]
  split
  · rename_i e
    exact iff_of_true rfl e
  rename_i h
  exact iff_of_false (show Two.Instr.incX (2:Fin 4)≠.halt by decide) h

theorem halts (x y : Nat) :
    Halts (Two.step program) (Two.stopped program) (start x y) ↔ x=1 := by
  constructor
  · rintro ⟨n,h⟩
    have e : Two.stopped program (iterateSource (Two.step program) (start x y) (2+n)) := by
      rw [Nat.add_comm,Two.Quotient.compose,Two.fixed h]
      exact h
    rw [Two.Quotient.compose,show iterateSource (Two.step program) (start x y) 2=
      Two.step program (Two.step program (start x y)) from rfl,route] at e
    split at e
    · assumption
    have loop (x i : Nat) :
        ¬Two.stopped program (iterateSource (Two.step program) ⟨2,x,y⟩ i) := by
      induction i generalizing x with
      | zero => change Two.Instr.incX (2:Fin 4)≠.halt;decide
      | succ i ih => exact ih (x+1)
    exact False.elim (loop _ _ e)
  intro h
  exact ⟨2,(stops x y).mpr h⟩

theorem physical {x y m : Nat} (h : 2^x+2^y≤m) (t : Nat) :
    detector.fires (Rule30.run (row x y m) t) ↔
      t=Bank.date (2*m+1) ∧ Halts (Two.step program) (Two.stopped program) (start x y) := by
  have d := detectorPair program (start x y) (fit x y m) (fit x y m) (live x y) t
  rw [stops,count,length h,show m+1+m=2*m+1 by omega] at d
  rw [halts]
  exact d

end Rule30.TrackSpool.Duo.Twins.Pair.Example
