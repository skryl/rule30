import Rule30.DoubleRouteDebit
import Rule30.DoublePeriod

/-!
The lower register survives on the moving rays. A change in the
written bit remains observable for all time, and the actual output
can be sampled again periodically, including after independent
interventions on the data and debit wires.
-/
namespace Rule30.Double.Route.Toffoli
open Rotor.Front.Pair.Compass.Switch (Strip)
open Ruler

/-- Overwriting the register cannot reach the upper program. -/
theorem above (x : Row) (v b : Bool) (t : Nat) (j : Int) (h : 210+t<j) :
    run (useDebit x v b) t j=run x (192+t) j := by
  rw [useDebit,← run_add,show 192+t=143+(49+t) by omega,run_add x]
  apply light_cone
  intro i lo _
  rw [put,if_neg (by omega),storedWrite,show 143=65+78 by decide,run_add x]
  apply light_cone
  intro k lk _
  rw [put,if_neg (by omega)]

/-- For any initial row, the register difference remains at the
leading differing cell, even through a common later debit edit. -/
theorem persists (x : Row) (b : Bool) (t : Nat) :
    Rightmost (run (useDebit x true b) t) (run (useDebit x false b) t) (198+t) := by
  have a : Rightmost (put (run x 65) 71 true) (put (run x 65) 71 false) 71 := by
    refine ⟨by simp [put],?_⟩
    intro i hi
    simp [put,show i≠71 by omega]
  have f : Rightmost (storedWrite x true) (storedWrite x false) 149 := a.after 78
  have g : Rightmost (put (storedWrite x true) 161 (!b))
      (put (storedWrite x false) 161 (!b)) 149 := by
    refine ⟨f.1,?_⟩
    intro i hi
    simp only [put,f.2 i hi]
  exact (g.after 49).after t

def period : Nat := 2^112

theorem cycle {x : Row} {m : Mask.Table} {s : State}
    (h : Strip x 400 (Mask.code m s)) (k : Nat) (j : Int) (l : 198≤j) :
    run x (period*k) (j+↑(period*k:Nat))=x j := by
  change frame x (period*k) j=x j
  induction k with
  | zero => simp [origin]
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (Mask.cycle m s h 101 (by decide) (period*k) j (by omega)).trans ih

private theorem upper (w d : Bool) (i j : Int) :
    Strip (run (report w d i j) 192) 400 (Mask.code (mask w d) (command w d i j 3)) := by
  have e := (stored (mask w d)).controller (mask w d) (command w d i j 3)
  rw [command,Compiler.position_atTime,source,(ready w d).position] at e
  rw [show 192=64*3 by decide,launch]
  exact e

theorem repeat_output (w d : Bool) (i j : Int) (k : Nat) :
    let x := report w d i j
    run x (192+period*k) (198+↑(period*k:Nat))=run x 192 198 := by
  dsimp only
  rw [run_add]
  exact cycle (upper w d i j) k 198 (by decide)

theorem repeat_forced (w d : Bool) (i j : Int) (v b : Bool) (k : Nat) :
    run (useDebit (report w d i j) v b) (period*k) (198+↑(period*k:Nat))=
      (v ^^ (d && b)) := by
  have h : Strip (useDebit (report w d i j) v b) 400
      (Mask.code (mask w d) (command w d i j 3)) := by
    intro n
    have e := above (report w d i j) v b 0 (400+n) (by omega)
    rw [run,Nat.add_zero] at e
    exact e.trans (upper w d i j n)
  rw [cycle h k _ (by decide)]
  exact (debit_forced w d i j v b).2.2

end Rule30.Double.Route.Toffoli
