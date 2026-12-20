import Rule30.LampStopBorrowScript

/-! Local interventions on the control and on the independently stored
operand. Each result includes the entire executable remaining script. -/
namespace Rule30.LampStop.Borrow.Script
open HiddenTile.Relay (put)
open Command (Op gate)

variable {x : Row} {j : Int} {g q : Bool} {k : Op} {u v : List Job}

theorem override (a : Port x j g (code (u++v))) (b : Bool) :
    let y := run x (ticks u)
    let p := j-↑(ticks u)
    let z := put y (p+1) b
    y (p+1)=value g u ∧ Port z p b (code v) ∧
      run z (ticks v) (p-↑(ticks v)+1)=value b v :=
  ⟨(reach a).state,(reach a).write b,final ((reach a).write b)⟩

theorem literal (a : Port x j g (code (u++.op k q::v))) (d : Bool) :
    let y := run x (ticks u)
    let p := j-↑(ticks u)
    let z := Command.set y p k d
    y (p-3)=q ∧ Port (run z 7) (p-7) (gate k (value g u) d) (code v) := by
  have h := reach a
  exact ⟨(command h).1,Command.act (Command.change (v:=code v) h d)⟩

theorem both (a : Port x j g (code (u++.op k q::v))) (s : Command.mask k=4)
    (b d : Bool) :
    let y := run x (ticks u)
    let p := j-↑(ticks u)
    let z := put (put y (p+1) b) (p-3) d
    y (p+1)=value g u ∧ y (p-3)=q ∧
      Port (run z 7) (p-7) (gate k b d) (code v) ∧
      run z (7+ticks v) (p-7-↑(ticks v)+1)=value (gate k b d) v := by
  have h := reach a
  have r := Command.rewrite_literal (v:=code v) (h.write b) s d
  refine ⟨h.state,(command h).1,r,?_⟩
  rw [run_add];exact final r

/-- A raw terminal borrow selects the next decrement. With q high the
second subtractor runs exactly when the first word was nonzero.
A low literal unconditionally enables it. -/
def branch (w z : List Bool) (q : Bool) : List Job :=
  [.sub w,.op 7 q,.sub z]

theorem branch_enable (w : List Bool) (q : Bool) :
    gate 7 (last true w) q=true ↔ q=false ∨ number w≠0 := by
  have e := underflow true w
  simp at e
  cases t : last true w <;> cases q <;> rw [t] at e <;> simp at e <;>
    simp [gate,Bool.toNat,e] <;> decide

theorem branch_live {w z : List Bool} (a : Port x j true (code (branch w z q++v))) :
    let t := 3*w.length
    let p := j-↑t
    let b := gate 7 (last true w) q
    Written x j 3 1 true w ∧
    (run x t (p+1)=true ↔ number w=0) ∧ run x t (p-3)=q ∧
    run x (t+7) (p-7+1)=b ∧
    Written (run x (t+7)) (p-7) 3 1 b z ∧
    Port (run x (t+7+3*z.length)) (p-7-↑(3*z.length:Nat)) (last b z) (code v) := by
  have h := subtract (w:=w) (v:=.op 7 q::.sub z::v) a
  have m := command h.2
  have f := subtract m.2
  dsimp only
  rw [run_add x (3*w.length+7),run_add x (3*w.length)]
  have z₀ := h.1.zero
  rw [show j+↑(1:Nat)-↑(3*w.length:Nat)=j-↑(3*w.length:Nat)+1 by omega] at z₀
  exact ⟨h.1,z₀,m.1,m.2.state,f⟩

theorem branch_edit {w z : List Bool} (a : Port x j true (code (branch w z q++v)))
    (b d : Bool) :
    let t := 3*w.length
    let p := j-↑t
    let y := put (put (run x t) (p+1) b) (p-3) d
    Written (run y 7) (p-7) 3 1 (!(b && d)) z ∧
    Port (run y (7+3*z.length)) (p-7-↑(3*z.length:Nat)) (last (!(b && d)) z) (code v) := by
  have h := subtract (w:=w) (v:=.op 7 q::.sub z::v) a
  have f := Command.rewrite_literal (k:=7) (q:=q) (v:=code (.sub z::v)) (h.2.write b) rfl d
  have e : gate 7 b d=(!(b && d)) := by cases b <;> cases d <;> rfl
  rw [e] at f
  dsimp only
  rw [run_add]
  exact subtract (v:=v) (w:=z) f

end Rule30.LampStop.Borrow.Script
