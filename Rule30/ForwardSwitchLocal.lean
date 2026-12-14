import Rule30.ForwardSwitchTable

/-!
The six local dates and the final correction work for every choice
of the five data bits and all higher rays. At the next launch the
same three values are loaded, for an ordinary uninterrupted orbit.
-/
namespace Rule30.ForwardSwitch
open RingScan ForwardReach ForwardBalance
open ForwardWall (Through)

structure Block where
  base : Tape
  slot : Place

structure Active (b : Block) : Prop where
  circuit : Circuit b.base b.slot
  span : b.slot.flight+2128<b.slot.period

def Block.d (b : Block) := b.slot.d
def Block.period (b : Block) := b.slot.period
def Block.power (b : Block) := b.slot.carry b.base
def Block.scheme (b : Block) := table b.slot.code (b.slot.mode b.base).flip
def Block.fix (b : Block) := correction b.slot.code (b.slot.mode b.base)
def Block.update (b : Block) := b.fix.step b.power
def Block.start (b : Block) := b.slot.flight+b.scheme.load
def Block.first (b : Block) := b.slot.flight+b.scheme.write
def Block.route (b : Block) := b.slot.flight+b.scheme.route
def Block.reload (b : Block) := b.slot.flight+b.scheme.reload
def Block.second (b : Block) := b.slot.flight+b.scheme.second
def Block.test (b : Block) := b.slot.flight+b.scheme.test
def Block.finish (b : Block) := b.slot.flight+b.fix.finish
def Block.view (b : Block) (x : Tape) (t : Nat) := frame (steps x t) b.d
def Block.loaded (b : Block) (x : Tape) := (b.view x b.start).low
def Block.visits (b : Block) (x : Tape) (k : Nat) := b.slot.visit x k

def Block.localRun (b : Block) (x : Tape) :=
  Both b.scheme (b.view x b.start) (b.view x b.first) (b.view x b.route)
    (b.view x b.reload) (b.view x b.second) (b.view x b.test)

variable {b : Block} {x z : Tape} {k t : Nat} {c : Context}

theorem Block.bounds (b : Block) :
    b.scheme.load<b.scheme.write ∧ b.scheme.write<b.scheme.route ∧
    b.scheme.route<b.scheme.reload ∧ b.scheme.reload<b.scheme.second ∧
    b.scheme.second<b.scheme.test ∧ b.scheme.test<b.fix.finish ∧ b.fix.finish≤2099 := by
  obtain ⟨a,e,f,g,h,_⟩ := early b.slot.code (b.slot.mode b.base).flip
  obtain ⟨i,j,_⟩ := late b.slot.code (b.slot.mode b.base)
  exact ⟨a,e,f,g,h,i,j⟩

theorem Active.order (h : Active b) :
    b.start<b.first ∧ b.first<b.route ∧ b.route<b.reload ∧
    b.reload<b.second ∧ b.second<b.test ∧ b.test<b.finish ∧ b.finish<b.period := by
  have := b.bounds
  have := h.span
  unfold Block.start Block.first Block.route Block.reload Block.second Block.test
    Block.finish Block.period
  omega

theorem Active.localRun (h : Active b) (a : Through x b.base b.d) :
    b.localRun x := by
  have m := h.circuit.arm.copy a
  have := b.bounds
  let v := steps x b.slot.flight
  have p := (early b.slot.code (b.slot.mode b.base).flip).2.2.2.2.2
    (v (b.d+1)) (cells v (b.d+1)).index
  unfold Block.localRun Block.view Block.d Block.start Block.first Block.route
    Block.reload Block.second Block.test
  rw [observed m _ (by omega),observed m _ (by omega),observed m _ (by omega),
    observed m _ (by omega),observed m _ (by omega),observed m _ (by omega)]
  exact p

theorem Active.low (h : Active b) (a : Through x b.base b.d) (e : t≤2099) :
    (b.view x (b.slot.flight+t)).low=entry b.slot.code true (b.slot.atContact x).index t := by
  have g := h.circuit.arm.copy a
  have := g.range
  rw [Block.view,Block.d,frame_low,steps_add,ForwardBalance.read,g.cone.observe (by omega) (by omega) t (by omega)]
  rfl

theorem Active.finish (h : Active b) (a : Through x b.base b.d) :
    (b.view x b.finish).low=b.update (b.loaded x) := by
  have := b.bounds
  have p := ((late b.slot.code (b.slot.mode b.base)).2.2 (b.slot.atContact x).index).1
  unfold Block.finish Block.loaded Block.start
  rw [h.low a (by omega),h.low a (by omega)]
  exact p

theorem Active.restored (h : Active b) (a : Through x b.base b.d) :
    b.loaded (steps x b.period)=(b.view x b.finish).low := by
  have := b.bounds
  have p := ((late b.slot.code (b.slot.mode b.base)).2.2 (b.slot.atContact x).index).2
    (b.slot.atContact (steps x b.slot.period)).d
  rw [decode,←h.circuit.contact a,restore] at p
  unfold Block.loaded Block.start Block.finish Block.period
  rw [h.low (h.circuit.refresh a) (by omega),h.low a (by omega)]
  exact p

theorem Active.step (h : Active b) (a : Through x b.base b.d) :
    b.loaded (steps x b.period)=b.update (b.loaded x) :=
  (h.restored a).trans (h.finish a)

def block (c : Context) (i : Nat) : Block := ⟨c.x,c.place i⟩

theorem enough (h : ForwardBalance.Ready c) {n : Nat} (e : c.f+12803≤n) :
    (c.candidate n).flight+2128<(c.candidate n).period := by
  have y := (Context.fresh h e).2.1
  unfold Context.endAt at y
  have := Nat.lt_two_pow_self (n:=n)
  change (c.first n-1-c.f-1)/2+2128<2^n
  omega

theorem located (h : ForwardBalance.Ready c) (i : Nat) :
    Active (block c i) ∧ c.f+12802+i≤(block c i).d := by
  obtain ⟨p,q,_⟩ := h.place i
  refine ⟨⟨p,?_⟩,q⟩
  unfold block Context.place
  dsimp only
  unfold choose
  split <;> apply enough h <;> omega

end Rule30.ForwardSwitch
