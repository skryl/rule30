import Rule30.Address

namespace Rule30.Address
open Pulse Plan.Packed CheckedStrip Writeback

variable {x : Row} {s : State} {o : Op}

theorem repr (s : State) : s.lane < 64 ∧ decode s.lane = s := by
  rcases s with ⟨a,b,c,d,e,f⟩
  decide +revert +kernel

theorem loaded.step (h : loaded x o s) :
    loaded (cell x (code o).period) o (cycle o s) ∧
    cell x (code o).lag 0 = probe o s := by
  have ok := verified o
  obtain ⟨fit,xs⟩ := repr s
  have hi : Ready x 45 (inputs o s.lane) := by rw [inputs,xs];exact h
  have own (i : Nat) : bit 64 (snapshot 64 (inputs o) 45) i s.lane = x i :=
    (get fit i).trans (hi i).symm
  have same := advance fit ok.1 hi
  simp only [outputs,xs] at same
  refine ⟨same,?_⟩
  have y := congrArg (fun r : Nat => r.testBit s.lane) ok.2
  simp only [Nat.testBit_and,ones_bit,pack_bit,fit,decide_true,Bool.and_true,Bool.true_and,xs] at y
  have a := trace own (code o).lag 0
  simpa [bit,y] using a.symm

theorem loaded.forever (h : loaded x o s) (n : Nat) :
    loaded (cell x ((code o).period*n)) o (execute o s n) := by
  induction n with
  | zero =>
    have z : cell x 0 = x := funext (fun j => start x j)
    rwa [Nat.mul_zero,z,execute]
  | succ n ih =>
    rw [Nat.mul_succ,step_rows,execute]
    exact ih.step.1

theorem previous (o : Op) (s : State) : next o (cycle o s) = s.addr := by
  change (s.addr ^^ o.val.testBit s.pair ^^ o.val.testBit s.pair) = s.addr
  cases s.addr <;> cases o.val.testBit s.pair <;> rfl

theorem memory (o : Op) (s : State) (j : Bool) :
    (cycle o s).atAddr j = (s.atAddr j ^^ decide (j = s.addr)) := by
  cases j <;> cases ha : s.addr <;> simp [State.atAddr,cycle,ha]

theorem selected (o : Op) (s : State) :
    (cycle o s).atAddr s.addr = !(s.atAddr s.addr) ∧
    (cycle o s).atAddr (!s.addr) = s.atAddr (!s.addr) := by
  simp [memory]

/-- On the ordinary orbit the old selector chooses exactly one write.
The next read into the separate result site uses that new bit. -/
theorem handoff (h : loaded x o s) (n : Nat) :
    let y := cell x ((code o).period*n)
    let t := execute o s n
    let u := cycle o t
    loaded (cell y (code o).period) o u ∧
    u.atAddr t.addr = !(t.atAddr t.addr) ∧
    u.atAddr (!t.addr) = t.atAddr (!t.addr) ∧
    cell y ((code o).period+(code o).lag) 0 = (mask o u ^^ u.atAddr t.addr) := by
  have m := (h.forever n).step.1
  dsimp only
  rw [step_rows _ (code o).period,m.step.2,probe,previous]
  exact ⟨m,(selected o _).1,(selected o _).2,rfl⟩

def site (j : Bool) : Int := if j then 2 else 1
def change (x : Row) (i : Int) : Row := put x i (!x i)
def toggle (s : State) (j : Bool) : State :=
  if j then {s with one := !s.one} else {s with zero := !s.zero}

theorem loaded.read (h : loaded x o s) (j : Bool) : x (site j) = s.atAddr j := by
  cases j
  · exact h 1
  · exact h 2

theorem loaded.edit (h : loaded x o s) (j : Bool) :
    loaded (change x (site j)) o (toggle s j) := by
  intro i
  rw [change,put,h i,h.read j]
  match i with
  | 0 | 1 | 2 => cases j <;> rfl
  | i+3 =>
    rw [if_neg (by cases j <;> simp [site] <;> omega)]
    cases i with
    | zero => cases j <;> rfl
    | succ i =>
      match i with
      | 0 | 1 | 2 | _+3 => cases j <;> rfl

theorem loaded.redirect (h : loaded x o s) :
    loaded (change x 3) o {s with addr := !s.addr} := by
  intro i
  have bit : x 3 = s.addr := h 3
  rw [change,put,h i,bit]
  match i with
  | 0 | 1 | 2 | 3 => rfl
  | i+4 =>
    rw [if_neg (by omega)]
    match i with
    | 0 | 1 | 2 | _+3 => rfl

/-- Changing only the computed address switches which memory cell the
next round toggles. Neither stored value changes before that round. -/
theorem redirect (h : loaded x o s) (j : Bool) :
    let y := cell x (code o).period
    let z := change y 3
    y (site j) = z (site j) ∧
    cell y (code o).period (site j) ≠ cell z (code o).period (site j) := by
  have b := h.step.1
  dsimp only
  rw [b.read,b.redirect.read,b.step.1.read,b.redirect.step.1.read]
  refine ⟨rfl,?_⟩
  rw [memory o (cycle o s),memory o {cycle o s with addr := !(cycle o s).addr}]
  have same : ({cycle o s with addr := !(cycle o s).addr} : State).atAddr j =
      (cycle o s).atAddr j := rfl
  rw [same]
  cases j <;> cases e : (cycle o s).addr <;> simp

private theorem sensitivity (o : Op) (s : State) (j : Bool) :
    probe o (toggle s j) = (probe o s ^^ decide (j = next o s)) := by
  have m : mask o (toggle s j) = mask o s := by cases j <;> rfl
  have a : next o (toggle s j) = next o s := by cases j <;> rfl
  rw [probe,probe,m,a]
  cases j <;> cases next o s <;> simp [State.atAddr,toggle]

/-- Flip only one stored cell at a round boundary. The distinct
accumulator reacts exactly when this round wrote that cell. -/
theorem causal (h : loaded x o s) (j : Bool) :
    let y := cell x (code o).period
    cell (change y (site j)) (code o).lag 0 =
      (cell y (code o).lag 0 ^^ decide (j = s.addr)) := by
  have b := h.step.1
  dsimp only
  rw [(b.edit j).step.2,b.step.2,sensitivity,previous]

theorem computed (h : loaded x o s) (j : Bool) :
    let y := cell x (code o).period
    let z := cell y (code o).period
    y 3 = next o s ∧
    z (site j) = (y (site j) ^^ decide (j = next o s)) ∧
    cell (change z (site j)) (code o).lag 0 =
      (cell z (code o).lag 0 ^^ decide (j = next o s)) := by
  have b := h.step.1
  dsimp only
  refine ⟨b 3,?_,causal b j⟩
  rw [b.step.1.read,b.read,memory]
  rfl

def compile (f : Bool → Bool → Bool) : Op :=
  ⟨pack (fun i => f (i.testBit 0) (i.testBit 1)) 4,pack_lt ..⟩

theorem compiled (f : Bool → Bool → Bool) (s : State) :
    next (compile f) s = (s.addr ^^ f s.a s.b) := by
  have h : s.pair < 4 ∧ s.pair.testBit 0 = s.a ∧ s.pair.testBit 1 = s.b := by
    unfold State.pair
    cases s.a <;> cases s.b <;> decide
  simp only [next,compile,pack_bit,h.1,h.2.1,h.2.2,decide_true,Bool.true_and]

private def extra (s : State) (v : Bool) := {s with result := s.result ^^ v}

private theorem commute (s : State) (v : Bool) :
    cycle o (extra s v) = extra (cycle o s) v := by
  have t (a b c : Bool) : (a ^^ b ^^ c) = (a ^^ c ^^ b) := by
    cases a <;> cases b <;> cases c <;> decide
  unfold cycle
  simp only [extra]
  rw [show State.index {s with result := s.result ^^ v}=s.index by rfl,t]
  rfl

private theorem twice (u : State) :
    execute o u 2 = {u with
      one := u.one ^^ o.val.testBit u.pair, zero := u.zero ^^ o.val.testBit u.pair,
      result := (execute o u 2).result} := by
  have a : (execute o u 2).addr = u.addr := previous o u
  have b (z v w : Bool) :
      (z ^^ v ^^ (v ^^ w)) = (z ^^ w) ∧ (z ^^ !v ^^ !(v ^^ w)) = (z ^^ w) := by
    cases z <;> cases v <;> cases w <;> decide
  have eta (v : State) : v = ⟨v.a,v.b,v.addr,v.one,v.zero,v.result⟩ := rfl
  conv => lhs; rw [eta (execute o u 2),a]
  rw [show (execute o u 2).one = _ from (b u.one u.addr (o.val.testBit u.pair)).1,
      show (execute o u 2).zero = _ from (b u.zero u.addr (o.val.testBit u.pair)).2]
  rfl

theorem returns (o : Op) (s : State) : execute o s 8 = s := by
  have four : ∃ v, execute o s 4 = extra s v := by
    let v := (execute o s 4).result
    refine ⟨s.result ^^ v,?_⟩
    change execute o (execute o s 2) 2 = _
    rw [twice,twice]
    have cancel (x y : Bool) : (x ^^ y ^^ y) = x := by cases x <;> cases y <;> decide
    have undo (x y : Bool) : (x ^^ (x ^^ y)) = y := by cases x <;> cases y <;> decide
    simp only [State.pair,cancel,extra,undo]
    unfold v
    congr 1
    exact congrArg (fun z => (execute o z 2).result) (twice (o:=o) s).symm
  obtain ⟨v,h⟩ := four
  have shift (n : Nat) : execute o (extra s v) n = extra (execute o s n) v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [execute,execute,ih,commute]
  change execute o (execute o s 4) 4 = _
  rw [h,shift,h]
  have cancel (x y : Bool) : (x ^^ y ^^ y) = x := by cases x <;> cases y <;> decide
  simp [extra,cancel]

end Rule30.Address
