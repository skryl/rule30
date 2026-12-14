import Rule30.ForwardSwitchGate

/-!
The second address choice is a stored data bit. It is possible to
program its first two outcomes independently. Two visits later it is
unchanged on B visits. On C visits it changes exactly in the carry
class. In particular every station admits an execution taking both
branches infinitely often.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through)

def command (v : Triple) := !(if v.a then v.b else v.c)

def Block.advance (b : Block) (v : Triple) : Nat → Triple
  | 0 => v
  | k+1 => b.update (b.advance v k)

def Block.state (b : Block) (x : Tape) (k : Nat) := b.loaded (b.visits x k)

def Block.choice (b : Block) (x : Tape) (k : Nat) :=
  b.scheme.routeTo (b.view (b.visits x k) b.first)

def Block.request (b : Block) (u v : Bool) : Triple :=
  let m := !(u ^^ b.scheme.swap)
  ⟨true,m,(!(v ^^ b.scheme.swap)) ^^ b.fix.mask b.power true m⟩

variable {b : Block} {x : Tape} {s : Schedule} {l w t u y z : Frame}

theorem Both.command (h : Both s l w t u y z) :
    s.routeTo w=(ForwardSwitch.command l.low ^^ s.swap) := by
  rw [Schedule.routeTo,h.stored.1]
  rfl

theorem Block.toggled (b : Block) (v : Triple) :
    (b.update v).a=(!v.a) ∧ (b.update v).b=(!v.b) := ⟨rfl,rfl⟩

theorem twice (r : Correction) (power : Bool) (v : Triple) :
    r.step power (r.step power v)=⟨v.a,v.b,v.c ^^ power⟩ := by
  rcases v with ⟨a,b,c⟩
  rcases r with ⟨n,s,t⟩
  cases power <;> cases a <;> cases b <;> cases c <;> cases s <;> cases t <;> rfl

theorem Block.twice (b : Block) (v : Triple) :
    b.update (b.update v)=⟨v.a,v.b,v.c ^^ b.power⟩ :=
  ForwardSwitch.twice b.fix b.power v

theorem Block.four (b : Block) (v : Triple) :
    b.update (b.update (b.update (b.update v)))=v := by
  rw [b.twice,b.twice]
  simp

theorem Block.requested (b : Block) (u v : Bool) :
    (command (b.request u v) ^^ b.scheme.swap)=u ∧
    (command (b.update (b.request u v)) ^^ b.scheme.swap)=v := by
  simp [request,update,command,Correction.step]

theorem Active.run (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.localRun (b.visits x k) := h.localRun (h.circuit.retain a k)

theorem Active.next (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.state x (k+1)=b.update (b.state x k) := by
  rw [Block.state,Block.visits,Place.advance]
  exact h.step (h.circuit.retain a k)

theorem Active.current (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.state x k=b.advance (b.loaded x) k := by
  induction k with
  | zero => rw [Block.state,Block.visits,Place.visit,Nat.mul_zero,steps,Block.advance]
  | succ k ih => rw [h.next a,ih,Block.advance]

theorem Active.choice (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.choice x k=(command (b.state x k) ^^ b.scheme.swap) := (h.run a k).command

theorem Active.after_two (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.choice x (k+2)=(b.choice x k ^^ (!((b.state x k).a) && b.power)) := by
  rw [h.choice a,h.choice a,h.next a,h.next a,b.twice]
  unfold command
  cases (b.state x k).a <;> simp [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

theorem Active.four (h : Active b) (a : Through x b.base b.d) (k : Nat) :
    b.state x (k+4)=b.state x k ∧ b.choice x (k+4)=b.choice x k := by
  rw [h.choice a,h.choice a,h.next a,h.next a,h.next a,h.next a,b.four]
  exact ⟨rfl,rfl⟩

theorem Active.commands (h : Active b) (a : Through x b.base b.d)
    {u v : Bool} (p : b.loaded x=b.request u v) (k : Nat) :
    b.choice x (4*k)=u ∧ b.choice x (4*k+1)=v := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,h.choice a,h.choice a,h.next a,h.current a,Block.advance,p]
    exact b.requested _ _
  | succ k ih =>
    rw [Nat.mul_succ,(h.four a _).2,show 4*k+4+1=4*k+1+4 by omega,(h.four a _).2]
    exact ih

end Rule30.ForwardSwitch
