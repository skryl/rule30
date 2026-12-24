import Rule30.CouplerStripeSwitchRegisterWire

/-! Cancel the final 84 ticks of an idle return algebraically.
Replace those same controls by the incoming packet controls.
All three bits remain independent at the initial row. -/
namespace Rule30.WriteChain.Switch.Register
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 6000000
def push (q : Bits) (c : Bool × Bool) : Bits :=
  (q.1 ^^ (c.1 || c.2),q.2.1 ^^ (q.1 || c.1),q.2.2 ^^ (q.2.1 || q.1))

def undo (q : Bits) (c : Bool × Bool) : Bits :=
  let r := q.1 ^^ (c.1 || c.2)
  let s := q.2.1 ^^ (r || c.1)
  (r,s,q.2.2 ^^ (s || r))

theorem cancel (q : Bits) (c : Bool × Bool) : undo (push q c) c=q := by
  rcases q with ⟨r,s,z⟩
  cases c
  decide +revert +kernel

theorem step (x : Row) (t : Nat) :
    values (right x (t+1))=push (values (right x t)) (wires (right x t)) := by
  rw [values,advance,advance,advance]
  rfl

def rollback (q : Bits) : Nat → Bits
  | 0 => q
  | i+1 => undo (rollback q i) (pair blank (83-i))

def forward (p : Bool × Bool) (q : Bits) : Nat → Bits
  | 0 => rollback q 84
  | i+1 => push (forward p q i) (pair (mask p) i)

def gate (p : Bool × Bool) (r : Bool) : Bool :=
  if p.1 then (if p.2 then false else !r) else (if p.2 then r else true)

def update (p : Bool × Bool) (r s : Bool) : Bool :=
  if p.1 then (if p.2 then !r else r) else (if p.2 then r ^^ s else s)

def next (p : Bool × Bool) (r s : Bool) : Bool :=
  if p.1 then (if p.2 then r || !s else !r && !s)
  else (if p.2 then r && s else !(r && s))

theorem effect (p : Bool × Bool) (r s z : Bool) :
    forward p (r,s,z) 84=(r,s ^^ gate p r,z ^^ update p r s) := by
  cases p
  decide +revert +kernel

theorem consume (p : Bool × Bool) (r s z : Bool) :
    ((z ^^ update p r s) ^^ ((s ^^ gate p r) || r))=(z ^^ next p r s) := by
  cases p
  decide +revert +kernel

end Rule30.WriteChain.Switch.Register
