import Rule30.TwoFiveVelocityBorrow

/-! A single change at an arbitrarily late fixed-site return
switches every later growth interval in the zero-operand family. -/
namespace Rule30.Two.Feedback.Five.Stationary
open Recurrent (toggle)

variable {d : Loop} {x : Row}

theorem flip (r : d.Ready x) (a : d.a.a=0) (b : d.b.a=0) (i : Nat) :
    run (toggle x 0) (d.period*i) 0=(!run x (d.period*i) 0) := by
  induction i with
  | zero => simp [run,toggle]
  | succ i ih =>
    rw [Nat.mul_succ,run_add,run_add,(trace (Loop.edit r i)).result,
      (trace (Guarded.Ready.live r d.ticks d.cells i)).result,ih]
    simp [a,b]

theorem switch (d : Loop) (a : d.a.a=0) (b : d.b.a=0) (q : Bool) (i j : Nat) :
    let x := run (d.input q) (d.period*i)
    let y := toggle x 0
    let u := run x (d.period*j)
    let v := run y (d.period*j)
    (∀ s, y s≠x s ↔ s=0) ∧ Trace d u ∧ Trace d v ∧
      d.first v 0=(!d.first u 0) ∧ d.second v 0=(!d.second u 0) ∧
      run v d.period 0=(!run u d.period 0) := by
  have r := d.ready q i
  have h := trace (Guarded.Ready.live r d.ticks d.cells j)
  have g := trace (Loop.edit r j)
  have e := flip r a b j
  have low : d.first (run (toggle (run (d.input q) (d.period*i)) 0) (d.period*j)) 0=
      (!d.first (run (run (d.input q) (d.period*i)) (d.period*j)) 0) := by
    rw [g.first,h.first,e]
    simp [Rearm.Command.apply,a]
  refine ⟨fun s => Recurrent.toggle_one ..,h,g,low,?_,?_⟩
  · rw [g.second,h.second,low]
  rw [g.result,h.result,e]
  simp [a,b]

end Rule30.Two.Feedback.Five.Stationary
