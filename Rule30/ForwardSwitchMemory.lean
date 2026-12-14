import Rule30.ForwardSwitchEcho

/-!
Keep the entire suffix at a chosen phase. A full return acts on this
suffix by a single permutation. Both directions preserve agreement
on every finite prefix. Thus even sites above the two target cells
have a common lossless representation during the recurring updates.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through)

def Block.store (b : Block) (t : Nat) (v : Tape) : Tape := fun i =>
  if i≤b.d then steps b.base t i else v (i-(b.d+1))

def Block.suffix (b : Block) (x : Tape) : Tape := fun i => x (b.d+1+i)

def Block.forward (b : Block) (t : Nat) (v : Tape) :=
  b.suffix (steps (b.store t v) b.period)

def Block.backward (b : Block) (t : Nat) (v : Tape) :=
  b.suffix (passes (b.store t v) b.period)

def Block.memory (b : Block) (x : Tape) (k t : Nat) :=
  b.suffix (steps (b.visits x k) t)

def Agree (n : Nat) (x y : Tape) := ∀ i, i<n → x i=y i

variable {b : Block} {x y z : Tape} {k t n : Nat}

theorem Block.prefix (b : Block) (t : Nat) (v : Tape) :
    Through (b.store t v) (steps b.base t) b.d :=
  fun i h => by rw [store,if_pos h]

theorem Block.unpack (b : Block) (t : Nat) (v : Tape) :
    b.suffix (b.store t v)=v := by
  funext i
  rw [suffix,store,if_neg (by omega),Nat.add_sub_cancel_left]

theorem Block.exact (b : Block) (e : Through x (steps b.base t) b.d) :
    b.store t (b.suffix x)=x := by
  funext i
  rw [store]
  split
  next h => exact (e i h).symm
  next h => rw [suffix,Nat.add_sub_of_le (by omega)]

theorem Block.below (b : Block) (t : Nat) (a : Agree n x y) :
    Through (b.store t x) (b.store t y) (b.d+n) := by
  intro i h
  rw [store,store]
  split
  · rfl
  exact a _ (by omega)

theorem Block.agree (b : Block) (h : Through x y (b.d+n)) :
    Agree n (b.suffix x) (b.suffix y) := fun i e => h _ (by omega)

theorem Block.forward_agree (b : Block) (t : Nat) (a : Agree n x y) :
    Agree n (b.forward t x) (b.forward t y) := b.agree ((b.below t a).time _)

theorem Block.backward_agree (b : Block) (t : Nat) (a : Agree n x y) :
    Agree n (b.backward t x) (b.backward t y) := by
  apply b.agree
  apply ForwardReach.backward (t:=b.period)
  rw [cancel,cancel]
  exact b.below t a

theorem Active.driving (h : Active b) (t : Nat) :
    Through (steps (steps b.base t) b.period) (steps b.base t) b.d :=
  (h.circuit.shift t).before

theorem Active.again (h : Active b) (a : Through x (steps b.base t) b.d) :
    Through (steps x b.period) (steps b.base t) b.d :=
  fun i e => (a.time _ i e).trans (h.driving t i e)

theorem Active.previous (h : Active b) (a : Through x (steps b.base t) b.d) :
    Through (passes x b.period) (steps b.base t) b.d := by
  apply ForwardReach.backward (t:=b.period)
  rw [cancel]
  exact fun i e => (a i e).trans (h.driving t i e).symm

theorem Active.inverse (h : Active b) (t : Nat) (v : Tape) :
    b.backward t (b.forward t v)=v ∧ b.forward t (b.backward t v)=v := by
  constructor
  · rw [Block.backward,Block.forward,b.exact (h.again (b.prefix t v)),
      reverse_cancel,b.unpack]
  · rw [Block.forward,Block.backward,b.exact (h.previous (b.prefix t v)),
      cancel,b.unpack]

theorem Active.equivalent (h : Active b) (t : Nat) :
    Agree n (b.forward t x) (b.forward t y) ↔ Agree n x y := by
  refine ⟨?_,b.forward_agree t⟩
  intro a
  have k := b.backward_agree t a
  rwa [(h.inverse _ _).1,(h.inverse _ _).1] at k

theorem Active.memory (h : Active b) (a : Through x b.base b.d) (k t : Nat) :
    b.memory x (k+1) t=b.forward t (b.memory x k t) ∧
    b.backward t (b.memory x (k+1) t)=b.memory x k t := by
  have m := (h.circuit.retain a k).time t
  have p : b.memory x (k+1) t=b.forward t (b.memory x k t) := by
    unfold Block.memory Block.visits Block.forward
    rw [Place.advance,b.exact m,←steps_add,←steps_add,Nat.add_comm b.slot.period]
    rfl
  rw [p,(h.inverse _ _).1]
  exact ⟨rfl,rfl⟩

end Rule30.ForwardSwitch
