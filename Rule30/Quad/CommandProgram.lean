import Rule30.Quad.CommandGate

/-!
Every nonempty finite program can be repeated indefinitely on a
single ordinary orbit. The tape of controller bits is eventually
periodic. Its words may be circulated without changing the physical
alignment.
-/
namespace Rule30.Quad.Command
open FiniteDriver (Machine)
open Motion (Tape)

def device (op : Op) :=
  (MotionDriver.emit (issue op)).comp
    ((Adapter.driver Adapter.sensor 34 10).comp
      (Compact.driver.comp ((MotionDriver.leave 21).comp (MotionDriver.emit recover))))

theorem execute (op : Op) (v : Tape) : (device op).run v=controller op v := by
  rw [device,Machine.combine,MotionDriver.emit_ok,Machine.combine,Adapter.feed_run,
    Machine.combine,Machine.combine,MotionDriver.leave_ok,MotionDriver.emit_ok]
  rfl

theorem delayed (op : Op) : (device op).delayed := by
  cases op <;> exact fun _ _ => rfl

def circuit : List Op → Machine
  | [] => Machine.identity
  | o::tail => (device o).comp (circuit tail)

theorem append (s t : List Op) (v : Tape) :
    (circuit (s++t)).run v=(circuit s).run ((circuit t).run v) := by
  induction s with
  | nil => rfl
  | cons o s ih =>
    rw [List.cons_append,circuit,circuit,Machine.combine,Machine.combine,ih]

private theorem unique (m : Machine) (h : m.delayed) (v : Tape) (e : m.run v=v) :
    m.source=v := by
  have q (n : Nat) : m.history m.source n=m.history v n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have z := congrFun e n
      have u := congrFun (m.fixed h) n
      rw [Machine.run,ih,h] at u
      rw [Machine.run,h] at z
      rw [Machine.history,Machine.history,ih,←z,←u]
  funext i
  have z := congrFun e i
  have u := congrFun (m.fixed h) i
  rw [Machine.run,q,h] at u
  rw [Machine.run,h] at z
  exact u.symm.trans z

structure Program where
  op : Op
  rest : List Op

def Program.ops (p : Program) := p.op::p.rest
def Program.wire (p : Program) := (circuit p.ops).source

def Program.rotate (p : Program) := match p.rest with
  | [] => p
  | a::s => ⟨a,s++[p.op]⟩

theorem Program.turned (p : Program) : p.rotate.ops=p.rest++[p.op] := by
  cases p with
  | mk a s => cases s <;> rfl

theorem Program.delay (p : Program) : (circuit p.ops).delayed :=
  (delayed p.op).comp (circuit p.rest)

theorem Program.begin (p : Program) : p.wire=controller p.op p.rotate.wire := by
  let v := (circuit p.rest).run p.wire
  have q : (device p.op).run v=p.wire := by
    have e : (circuit p.ops).run p.wire=p.wire := (circuit _).fixed p.delay
    rw [ops,circuit,Machine.combine] at e
    exact e
  have r : (circuit p.rotate.ops).run v=v := by
    rw [turned,append,show circuit [p.op]=(device p.op).comp Machine.identity by rfl,
      Machine.combine]
    change (circuit p.rest).run ((device p.op).run v)=v
    rw [q]
  have w : p.rotate.wire=v := unique _ p.rotate.delay v r
  rw [w,←execute,q]

theorem Program.periodic (p : Program) :
    ∃ k d : Nat, 0<d ∧ k+d≤(circuit p.ops).state.count ∧
      ∀ i≥k, p.wire (i+d)=p.wire i := (circuit _).periodic

variable {x : Row} {b : Bool} {p : Program}

theorem instruction (h : Input x p.wire b) :
    run x 8 1=apply p.op b (x 7) ∧
    Input (run x 272) p.rotate.wire (apply p.op b (x 7)) := by
  rw [p.begin] at h
  exact ⟨h.run8.2,h.round⟩

def current (p : Program) : Nat → Program
  | 0 => p
  | n+1 => (current p n).rotate

def result (x : Row) (i : Nat) := run x (i*272+8) 1
def data (x : Row) (i : Nat) := run x (i*272) 7
def prior (x : Row) (i : Nat) := !(run x (i*272) 6)

theorem starts (h : Input x p.wire b) : prior x 0=b := by
  change (!x 6)=b
  rw [h.data,Bool.not_not]

theorem continuing (h : Input x p.wire b) (n : Nat) :
    Input (run x (n*272)) (current p n).wire (prior x n) := by
  induction n with
  | zero => rw [starts h];exact h
  | succ n ih =>
    have e := (instruction ih).2
    have q : prior x (n+1)=apply (current p n).op (prior x n) (run x (n*272) 7) := by
      rw [prior,Nat.succ_mul,run_add,e.data,Bool.not_not]
    rw [q,current,Nat.succ_mul,run_add]
    exact e

theorem computer (h : Input x p.wire b) (n : Nat) :
    result x n=apply (current p n).op (prior x n) (data x n) ∧
    prior x (n+1)=result x n := by
  obtain ⟨a,c⟩ := instruction (continuing h n)
  rw [result,run_add,a]
  refine ⟨rfl,?_⟩
  rw [prior,prior,Nat.succ_mul,run_add,c.data,Bool.not_not,prior]

end Rule30.Quad.Command
