import Rule30.CyclicScanTiming

/-! A positive-duration simulation in the project's Simulation sense.
Input and generated heads have physical readouts up to terminal. Beyond
the second pass only the periodic source and the permanent quiet orbit
are related. No serial physical head is asserted for that infinite tail. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open CyclicBank (move beginTape program Stops)

def active (v : List Bool) (n : Nat) :=
  ∀ k<n, ¬CTS.halted (move (beginTape v) k)

def represents (c : CTS.Config program) (x : Row) :=
  ∃ v n, active v n ∧ c=move (beginTape v) n ∧ x=run (code.row v) (date v n)

theorem terminal (v : List Bool) :
    move (beginTape v) (schedule v).length=state (odd v) ((encode v).flatMap (result (odd v))) := by
  obtain ⟨p,q,_⟩ := rounds v
  rw [schedule.size,CyclicBank.move.join,p,q]

theorem close (v : List Bool) (h : Stops (beginTape v)) :
    CTS.halted (move (beginTape v) (schedule v).length) := by
  rw [terminal]
  exact (exhausted _ _).mpr ((stops v).mp h)

theorem limit {v : List Bool} {n : Nat} (a : active v n) (h : Stops (beginTape v)) :
    date v n≤report (encode v).length :=
  date.bound v n (Nat.le_of_not_gt fun l => a _ l (close v h))

theorem initial (v : List Bool) : represents (beginTape v) (code.row v) :=
  ⟨v,0,fun _ l => by omega,rfl,by rw [date.start,run]⟩

theorem finish {c x} (r : represents c x) (h : CTS.halted c) :
    Balance.detector.eventually x := by
  obtain ⟨v,n,a,rfl,rfl⟩ := r
  have z : Stops (beginTape v) := ⟨n,h⟩
  have b := limit a z
  have p := ((firstReport v _).mpr ⟨z,rfl⟩).1
  exact ⟨report (encode v).length-date v n,by rw [←run_add,Nat.add_sub_of_le b];exact p⟩

theorem advance {c x} (r : represents c x) (h : ¬CTS.halted c) :
    ∃ k : Nat, 0<k ∧ represents (CTS.next c) (run x k) ∧
      (∀ j, j<k → ¬Balance.detector.fires (run x j)) := by
  obtain ⟨v,n,a,rfl,rfl⟩ := r
  have b : active v (n+1) := by
    intro j l
    by_cases e : j=n
    · rw [e];exact h
    exact a j (by omega)
  have u := date.step v n
  refine ⟨date v (n+1)-date v n,by omega,⟨v,n+1,b,?_,?_⟩,?_⟩
  · rw [CyclicBank.move.join];rfl
  · rw [←run_add,Nat.add_sub_of_le (Nat.le_of_lt u)]
  intro j l q
  rw [←run_add] at q
  have z : Stops (beginTape v) := (correct v).mpr ⟨_,q⟩
  have f := limit b z
  have m := ((firstReport v _).mpr ⟨z,rfl⟩).2 _ q
  omega

def sim : Simulation (@CTS.next program) (@CTS.halted program) Balance.detector :=
  ⟨represents,finish,advance⟩

def certificate : CTS.Certificate program :=
  ⟨code,Balance.detector,sim,initial⟩

end Rule30.CyclicScan
