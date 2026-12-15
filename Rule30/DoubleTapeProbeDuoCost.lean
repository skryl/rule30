import Rule30.DoubleTapeProbeDuoBudget

/-! The allocated sizes R and S are linear in the starting
magnitudes and the number of instructions. Their product C bounds
the length of the next physical operation up to a constant factor. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

variable {Q : Type} {u : Control Q} {c : Two.Config Q} {s : Store} {x y B : Nat}

def Limited (s : Store) (B : Nat) : Prop :=
  base s≤2*B+8 ∧ height s≤2*B+1

theorem Limited.more (t : Limited s B) : Limited s (B+1) :=
  ⟨by have := t.1;omega,by have := t.2;omega⟩

theorem Limited.capacity (t : Limited s B) :
    Duo.capacity s≤(2*B+8)*(2*B+1) := by
  rw [Duo.capacity.eq]
  exact Nat.mul_le_mul t.1 t.2

theorem Limited.command (t : Limited s B) (h : Holds s x y)
    (a : x≤B) (b : y≤B) (i : Two.Instr Q) : Limited (Duo.command s i) (B+1) := by
  cases i <;> rw [Duo.command]
  · by_cases l : x+1<base s
    · rw [(h.incLow l).1]
      exact t.more
    have e : x+1=base s := by have := h.small;omega
    rw [(h.incCarry e).1]
    refine ⟨?_,t.more.2⟩
    change radix (s.k+1)≤_
    rw [radix.double,←show base s=radix s.k from rfl]
    omega
  · by_cases l : y+1<height s
    · rw [(h.incHigh l).1]
      exact t.more
    have e : y+1=height s := by have := h.short;omega
    rw [(h.incTop e).1]
    refine ⟨t.more.1,?_⟩
    change 2^(s.l+1)≤_
    rw [Nat.pow_succ,←show height s=2^s.l from rfl]
    omega
  · rw [decX]
    split <;> exact t.more
  · rw [decY]
    split <;> exact t.more
  exact t.more

def Sized (c : Two.Config Q) (B : Nat) := c.x≤B ∧ c.y≤B

theorem Sized.step (a : Sized c B) (p : Q → Two.Instr Q) :
    Sized (Two.step p c) (B+1) := by
  obtain ⟨r,t⟩ := a
  unfold Two.step
  cases p c.pc with
  | incX t => simp only [Sized];omega
  | incY t => simp only [Sized];omega
  | decX n z => by_cases l : c.x=0 <;> simp only [Sized,l,if_true,if_false] <;> omega
  | decY n z => by_cases l : c.y=0 <;> simp only [Sized,l,if_true,if_false] <;> omega
  | halt => simp only [Sized];omega

structure Within (u : Control Q) (c : Two.Config Q) (B : Nat) : Prop where
  spec : Matches u c
  sized : Sized c B
  limit : Limited u.data B

theorem Within.ready (c : Two.Config Q) : Within (encode c) c (c.x+c.y) := by
  refine ⟨encode.ready c,⟨by omega,by omega⟩,?_,?_⟩
  · change 8*2^bits (c.x/8)≤_
    have := (bits.bound (c.x/8)).2
    omega
  change 2^bits c.y≤_
  have := (bits.bound c.y).2
  omega

theorem Within.step (a : Within u c B) (p : Q → Two.Instr Q) :
    Within (act p u) (Two.step p c) (B+1) :=
  ⟨a.spec.step p,a.sized.step p,a.limit.command a.spec.2 a.sized.1 a.sized.2 (p u.pc)⟩

theorem Within.iterate (a : Within u c B) (p : Q → Two.Instr Q) (n : Nat) :
    Within (iterateSource (act p) u n) (iterateSource (Two.step p) c n) (B+n) := by
  induction n generalizing u c B with
  | zero => exact a
  | succ n ih =>
    rw [show B+n.succ=B+1+n by omega]
    exact ih (a.step p)

theorem successor {A : Type} (f : A → A) (a : A) (n : Nat) :
    iterateSource f a (n+1)=f (iterateSource f a n) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih (f a)

theorem physical (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let s := (execute p c n).data
    let r := (execute p c (n+1)).data
    let B := c.x+c.y+n
    Leg s r ∧ capacity s≤(2*B+8)*(2*B+1) := by
  have t := (Within.ready c).iterate p n
  dsimp only [execute]
  rw [successor]
  exact ⟨Leg.command t.spec.2.valid _,t.limit.capacity⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
