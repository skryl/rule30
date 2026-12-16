import Rule30.CyclicScanBobbinCircuitCompile

/-! A computed signal can create a one at any chosen absolute position modulo five, or no one at all. Side-by-side routing restores the cursor after each item. A final constant suffix can set the write cursor independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Circuit
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

def shell (r : Digit) : Tape := List.replicate ((r.val+2)%5) 3
def close (r : Digit) : Tape := List.replicate (5-(r.val+2)%5) 3
def choose (r : Digit) (b : Bool) : Tape := if b then [r] else []

theorem select (r : Digit) (b : Bool) :
    send 0 (shell r ++ interim b b ++ close r)=⟨0,choose r b⟩ := by
  decide +revert +kernel

variable {ι : Type} {σ : ι → Bool} {x : Board ι} {k : Nat} {b : Bool}

/-- Two fresh copies of a signal enter the AND template. At its last
generation a balanced pair of 3-runs chooses the output position. -/
def route (k : Nat) (r : Digit) (x : Board ι) :=
  fixed (k+2) (shell r) ++ Gate.both.install k x x ++ fixed (k+2) (close r)

theorem routed (h : Runs k (values σ x) (pulse b)) (r : Digit) :
    Runs (k+3) (values σ (route k r x)) (choose r b) := by
  have a : Runs (k+2) (values σ (Gate.both.install k x x)) (interim b b) := by
    have g : Runs 1 (Gate.both.apply (pulse b) (pulse b)) (pattern b b) :=
      Runs.step (Gate.both.starts b b)
    exact (wires Gate.both.plan h h).chain (g.chain (Runs.step (blend b b)))
  rw [route,values.append,values.append]
  exact (((fixed.produces σ _ _).append a).append (fixed.produces σ _ _)).chain
    (Runs.step (select r b))

theorem joined (σ : ι → Bool) (x : Board ι) (u : Tape)
    (h : Runs (k+1) (values σ x) u) (a : Tape) :
    turns ⟨0,values σ (x++fixed k a)⟩ (k+1)=pre u (send 0 a) := by
  rw [values.append]
  have f := fixed.produces σ k a
  generalize values σ x=v at *
  generalize values σ (fixed k a)=w at *
  clear x
  induction k generalizing v w with
  | zero =>
    rw [Runs,Runs] at h
    rw [Runs] at f
    change send 0 (v++w)=_
    rw [send.append,h.1,h.2,f]
  | succ k ih =>
    rw [Runs] at h f
    rw [Nat.add_comm _ 1,turns.add]
    have e : turns ⟨0,v++w⟩ 1=⟨0,(send 0 v).ones++(send 0 w).ones⟩ := by
      change send 0 (v++w)=_
      rw [send.append,h.1,pre,f.1]
    rw [e]
    exact ih _ h.2 _ f.2

theorem advance (m : Nat) : send 0 (List.replicate m 3)=⟨phase m,[]⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ',send.append,ih,phase.add]
    rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Circuit
