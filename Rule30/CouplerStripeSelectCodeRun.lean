import Rule30.CouplerStripeSelectCodeTape

/-! Every prefix of every finite sequence, including one
stage every 64 ticks. The next pair sees the exact new address.
Positions and elapsed times are independent of the address values. -/
namespace Rule30.WriteChain.Select.Code
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)

def value (xs : List Entry) (b : Bool) := follow (xs.map Prod.snd) b

theorem append (xs ys : List Entry) : elapsed (xs++ys)=elapsed xs+elapsed ys := by
  induction xs with
  | nil => simp [elapsed]
  | cons a xs ih => rw [List.cons_append,elapsed,ih,elapsed,Nat.add_assoc]

theorem run {x : Row} (xs ys : List Entry) (b : Bool) (h : Has x (xs++ys) b) :
    Has (right x (elapsed xs)) ys (value xs b) := by
  induction xs generalizing x b with
  | nil =>
    rw [elapsed,Switch.Register.start]
    exact h
  | cons a xs ih =>
    rw [List.cons_append] at h
    rw [elapsed,Switch.Register.add]
    exact ih _ h.step

theorem contact (xs : List Entry) (a : Entry) (ys : List Entry) (b : Bool) :
    Action (seed (xs++a::ys) b) (elapsed xs) (size ys) a.1 a.2 (value xs b) :=
  (run xs (a::ys) b (start _ _)).ready.act

theorem handoff (xs : List Entry) (a c : Entry) (ys : List Entry) (b : Bool) :
    let x := seed (xs++a::c::ys) b
    let t := elapsed xs
    let u := t+delay a.1
    let i := size (c::ys)
    let j := size ys
    Action x t i a.1 a.2 (value xs b) ∧
    Action x u j c.1 c.2 (right x u i) ∧
    (a.2.fresh=true → right x u i=right x u (if value xs b then i+2 else i+5)) := by
  dsimp only
  have h := run xs (a::c::ys) b (start _ _)
  have e := h.step
  rw [←Switch.Register.add] at e
  refine ⟨h.ready.act,?_,h.ready.act.reuse⟩
  rw [e.command.1]
  exact e.ready.act

def short (rs : List Record) := rs.map fun r => (0,r)

theorem length (rs : List Record) : elapsed (short rs)=64*rs.length := by
  induction rs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,Nat.mul_succ,←ih,Nat.add_comm]
    rfl

theorem compact (xs ys : List Record) (r : Record) (b : Bool) :
    let x := seed (short (xs++r::ys)) b
    Action x (64*xs.length) (128*↑ys.length) 0 r (follow xs b) := by
  have h := contact (short xs) (0,r) (short ys) b
  rw [length,size,length,show (2:Int)*↑(64*ys.length:Nat)=128*↑ys.length by omega] at h
  have e : value (short xs) b=follow xs b := by simp [value,short,Function.comp_def]
  rw [e] at h
  simpa [short] using h

end Rule30.WriteChain.Select.Code
