import Rule30.BobbinLogicReturnCyclerTwinProductDigit

/-! Capacity of any common-history controller for a Trio operand.
The two tested quotients can have arbitrary tails as long as one
extends the other by a whole number of units, up to one-sweep
respelling. The length of the history is unrestricted. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail.Inlet
open Calls.Tail.Trio (unit)
open Calls.Ages.Fold (Same SendsTo state)
open Action (rep act below)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def allowed (x : Digit) : Bool := x == 2 || x == 3 || x == 4

private def short (v : Tape) : Bool :=
  v.isEmpty || v.length == 5 || v.take 10 == [0,0,2,2,2,2,2,4,4,4]

private def shape (w : Tape) := short (send 0 w).ones

private theorem necessary {w : Tape} {a : Nat} (h : Same w (rep unit a)) :
    shape w = true := by
  unfold shape
  rw [show send 0 w = _ from h]
  unfold short
  cases a with
  | zero => rfl
  | succ a =>
    cases a with
    | zero => rfl
    | succ a =>
      have k : (send 0 (rep unit (a+2))).ones.take 10 = [0,0,2,2,2,2,2,4,4,4] := by
        rw [rep,rep,send.append,send.append]
        rfl
      simp [short,k]

abbrev block := rep unit 5
private def first := (send 0 block).ones
private def second (x : Digit) := (send x first).ones
private def third (x y : Digit) := (send y (second x)).ones

private theorem early (x : Digit) :
    shape first = false ∧ shape (second x) = false := by
  unfold shape second first
  simp only [← Exact.sendFast.eq]
  decide +revert +kernel

private theorem classify (x y : Digit) :
    allowed x = false → shape (third x y) = false ∧ (send 0 (third x y)).write ≠ 0 := by
  unfold shape third second first
  simp only [← Exact.sendFast.eq]
  decide +revert +kernel

private theorem neutral {w : Tape} {p : Digit} {s : Tape}
    (h : act w (p::s) = p::s) :
    (send 0 w).write = 0 ∧ act (send p w).ones s = s := by
  rw [act,List.cons.injEq,Action.translate] at h
  exact ⟨(show ∀i j : Digit, i+j=i → j=0 by decide) _ _ h.1, h.2⟩

theorem inspect {s : Tape} {a : Nat} (h : SendsTo (0::s) block (0::s) (rep unit a)) :
    ∃x y t, s = x::y::t ∧ allowed x = true := by
  rcases h with ⟨e,f⟩
  cases s with
  | nil => exact False.elim (Bool.false_ne_true ((early 0).1.symm.trans (necessary f)))
  | cons x s =>
    cases s with
    | nil => exact False.elim (Bool.false_ne_true ((early x).2.symm.trans (necessary f)))
    | cons y s =>
      refine ⟨x,y,s,rfl,?_⟩
      cases k : allowed x with
      | true => rfl
      | false =>
        have h := neutral (neutral (neutral e).2).2
        have c := classify x y k
        cases s with
        | nil => exact False.elim (Bool.false_ne_true (c.1.symm.trans (necessary f)))
        | cons z t => exact False.elim (c.2 (neutral h.2).1)


private theorem strip {u v w : Tape} (h : Same (u++w) (v++w)) : Same u v := by
  unfold Same at h
  rw [send.append,send.append] at h
  have q : (send 0 u).write = (send 0 v).write := by
    have e := congrArg State.write h
    change (send (send 0 u).write w).write = (send (send 0 v).write w).write at e
    rw [Action.translate, Action.translate w (send 0 v).write] at e
    exact (show ∀a b d : Digit, a+d=b+d → a=b by decide) _ _ _ e
  rw [q] at h
  exact state q (List.append_cancel_right (congrArg State.ones h))

/-- Two adjacent quotients, with identical phase histories. One sweep
of respelling is permitted on each output. -/
theorem cancel {s t u v w z : Tape} (h : SendsTo s w t z)
    (k : SendsTo s (u++w) t (v++z)) : SendsTo s u s v := by
  rcases k with ⟨e,f⟩
  rw [Action.append,←h.1] at e
  have g : act u s = s := by
    rw [←Calls.Tail.Infer.unique w (act u s),e,Calls.Tail.Infer.unique]
  rw [Action.below.product,g] at f
  refine ⟨g,strip (w:=z) ?_⟩
  unfold Same at f ⊢
  rw [← f]
  exact ((show Same (below u s) (below u s) from rfl).join (show Same z (below w s) from Eq.symm h.2))

/-- The suffix and initial cursor are fixed. Each low digit may choose
its own (nonempty) history, final cursor, slope and tail. The property
only asks for two quotients 0 and 1. -/
def Routes (v : Tape) (r : Digit) :=
  ∃ (s : Tape) (q : Digit) (a : Nat) (w : Tape),
    SendsTo (0::s) (rep unit r.val ++ v) (s++[q]) w ∧
    SendsTo (0::s) (rep unit (5+r.val) ++ v) (s++[q]) (rep unit a ++ w)

def nextPhase (d r : Digit) := (send 0 (rep unit r.val)).write + d

def admits (d r : Digit) : Bool :=
  let x := nextPhase d r
  x == 2 || x == 3 || x == 4

theorem phase {v : Tape} {r : Digit} (h : Routes v r) :
    admits (send 0 v).write r = true := by
  rcases h with ⟨s,q,a,w,e,f⟩
  rw [rep.add,List.append_assoc] at f
  obtain ⟨x,y,z,rfl,g⟩ := inspect (cancel e f)
  have k := e.1
  rw [act,send.append,List.cons_append] at k
  have j := (List.cons.inj k).1
  change (send (send 0 (rep unit r.val)).write v).write=x at j
  rw [Action.translate] at j
  unfold admits nextPhase
  rw [j]
  exact g

/-- Uniform division cannot cover more than three low digits, even
when the updates may use different slopes and arbitrary durations. -/
theorem capacity (v : Tape) :
    ∃i j : Digit, i ≠ j ∧ ¬Routes v i ∧ ¬Routes v j := by
  have h : ∀d : Digit, (0-d)*3 ≠ (1-d)*3 ∧ admits d ((0-d)*3) = false ∧
      admits d ((1-d)*3) = false := by decide +kernel
  obtain ⟨k,u,w⟩ := h (send 0 v).write
  exact ⟨_,_,k,fun x => Bool.false_ne_true (u.symm.trans (phase x)),
    fun x => Bool.false_ne_true (w.symm.trans (phase x))⟩

theorem saturated {v : Tape} (a : Routes v 1) (b : Routes v 3) (c : Routes v 4) :
    (send 0 v).write = 1 ∧ ¬Routes v 0 ∧ ¬Routes v 2 := by
  have r : ∀d : Digit, admits d 1 = true → admits d 3 = true → admits d 4 = true →
      d = 1 ∧ admits d 0 = false ∧ admits d 2 = false := by decide +kernel
  obtain ⟨k,u,w⟩ := r _ (phase a) (phase b) (phase c)
  exact ⟨k,fun x => Bool.false_ne_true (u.symm.trans (phase x)),
    fun x => Bool.false_ne_true (w.symm.trans (phase x))⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Product.Tail.Inlet
