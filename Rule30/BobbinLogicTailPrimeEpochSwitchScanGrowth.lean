import Rule30.BobbinLogicTailPrimeEpochSwitchScanFlat

/-! Exact growth of the simultaneous word in a blank exterior.
The new leading pair copies the previous leading pair. Interior
updates may be different on every tick. -/

namespace Rule30.WriteChain.Scan

set_option maxHeartbeats 4000000

variable {w : Wave} {c b : Bool} {n r t : Nat}

/-- Every pair after the first reads the adjacent pair on its east. -/
theorem adjacent (h : Follows w) (c : Bool) (r t i : Nat) :
    rowWord w c r (t+1) (i+1) =
      write (get (rowWord w c r t i)) (rowWord w c r t (i+1)) := by
  unfold rowWord
  rw [show r+2*(i+1)=r+2*i+2 by omega,inPlace h _ (by omega),
    storedAt w c (r+2*i),readback]

def Edge (v : Word) (n : Nat) (b : Bool) :=
  v n=(true,b) ∧ ∀i, n<i → v i=(false,false)

theorem Edge.next (h : Follows w) (e : Edge (rowWord w c r t) n b) :
    Edge (rowWord w c r (t+1)) (n+1) b := by
  constructor
  · rw [adjacent h,e.1,e.2 _ (by omega)]
    cases b <;> rfl
  intro j hj
  cases j with
  | zero => omega
  | succ i =>
    rw [adjacent h,e.2 _ (by omega),e.2 _ (by omega)]
    rfl

theorem Edge.forever (h : Follows w) (e : Edge (rowWord w c r 0) n b) (s : Nat) :
    Edge (rowWord w c r s) (n+s) b := by
  induction s with
  | zero => exact e
  | succ s ih => exact ih.next h

/-- There is a changed pair within the currently occupied region at
every positive time difference. -/
theorem Edge.changed (h : Follows w) (e : Edge (rowWord w c r 0) n b)
    {s : Nat} (lt : t<s) :
    ¬Agree (n+s+1) (rowWord w c r s) (rowWord w c r t) := by
  intro a
  have p := a (n+s) (by omega)
  rw [(e.forever h s).1,(e.forever h t).2 _ (by omega)] at p
  exact Bool.noConfusion (congrArg Prod.fst p)

end Rule30.WriteChain.Scan
