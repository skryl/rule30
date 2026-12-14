import Rule30.ForwardChainStock

/-!
All transfers on one orbit. At each record, sample zero supplies the
four old data cells, sample one the two candidate values and sample
four the incoming selector and the chosen value. Sample five relays
that value to every third site and runs the next selector.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan RingScan.Carry

def base (p : Program) : Nat → Nat
  | 0 => 6
  | n+1 => base p n+(p n).width

def flag (p : Program) (n : Nat) := base p n+71

def value (p : Program) (s : Bool) : Nat → Bool
  | 0 => s
  | n+1 => (p n).data.eval (value p s n)

def stage (p : Program) (s : Bool) (n : Nat) := passes (seed p s) n

structure Snapshot (x y z w : Tape) (i : Nat) (m : Command) (s : Bool) : Prop where
  cells : read x i=m.data
  yes : y (i+8)=m.data.left
  no : y (i+34)=m.data.right
  selector : z (i+4)=s
  selected : z (i+57)=m.data.eval s
  clear : x (i+71)=false
  written : z (i+71)=(if z (i+4) then y (i+8) else y (i+34))
  relayed : ∀ k≤m.gap,w (i+71+3*k)=z (i+71)

variable {x : Tape} {i : Nat} {s : Bool} {p : Program}

theorem Snapshot.answer {y z w : Tape} {m : Command}
    (h : Snapshot x y z w i m s) : z (i+71)=m.data.eval s := by
  rw [h.written,h.selector,h.yes,h.no]
  rfl

theorem Entry.snapshot (e : Entry x i s p) :
    Snapshot x (passes x 1) (passes x 4) (passes x 5) i (p 0) s := by
  have b := e.block
  obtain ⟨u,v,d,r,_⟩ := b.gate
  refine ⟨b.data_bits,u,v,d,r,b.zeroes 0 (Nat.zero_le _),?_,?_⟩
  · rw [d,u,v,b.signal.1];rfl
  intro k h
  have q := b.received ((p 0).data.eval s) k h
  rw [show replace (passes x 4) (i+71) ((p 0).data.eval s)=passes x 4 from b.default.1] at q
  rw [b.signal.1]
  exact q

variable (p : Program) (s : Bool)

theorem ordered {n m : Nat} (a : n≤m) : base p n≤base p m := by
  induction a with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem spread {n m : Nat} (a : n<m) : base p n+89≤base p m := by
  have t : base p (n+1)≤base p m := ordered p a
  rw [base] at t
  have := width_bound (p n)
  omega

theorem increasing (n : Nat) : 6+89*n≤base p n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [base];have := width_bound (p n);omega

theorem sequence {x : Tape} {n : Nat}
    (e : Entry x (base p n) s (shift p n)) (k : Nat) :
    Entry (passes x k) (base p (n+k)) (value (shift p n) s k) (shift p (n+k)) := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [← Nat.add_assoc,passes,base,value]
    have a := ih.transfer
    rw [after] at a
    exact a

theorem active (n : Nat) : Entry (stage p s n) (base p n) (value p s n) (shift p n) := by
  have a : Entry (seed p s) (base p 0) s (shift p 0) := by rw [at_zero];exact first_entry _ _
  have t := sequence p s a n
  rw [at_zero,Nat.zero_add] at t
  exact t

theorem inspect (n : Nat) :
    Snapshot (stage p s n) (stage p s (n+1)) (stage p s (n+4)) (stage p s (n+5))
      (base p n) (p n) (value p s n) := by
  have e := (active p s n).snapshot
  simp only [stage,passes_add]
  exact e

theorem next_select (n : Nat) :
    stage p s (n+5) (base p (n+1)+4)=stage p s (n+4) (flag p n) := by
  rw [flag,(inspect p s n).answer]
  exact (inspect p s (n+1)).selector

def probe (p : Program) (s : Bool) (n : Nat) (v : Bool) :=
  replace (stage p s (n+4)) (flag p n) v

theorem delivery (n : Nat) (v : Bool) (k : Nat) (a : k≤(p n).gap) :
    scan (probe p s n v) (flag p n+3*k)=v := by
  rw [probe,stage,passes_add]
  exact (active p s n).block.received v k a

theorem response (n : Nat) (v : Bool) (k : Nat) :
    let i := n+1+k
    let y := passes (probe p s n v) (k+1)
    let t := value (shift p (n+1)) v k
    y (base p i+4)=t ∧ y (flag p i)=(p i).data.eval t := by
  have t := (active p s n).substitute v
  rw [after] at t
  have e : Entry (relay (stage p s n) (base p n) v) (base p (n+1)) v (shift p (n+1)) := t
  have b := (sequence p v e k).snapshot
  have u : passes (probe p s n v) (k+1)=
      passes (passes (relay (stage p s n) (base p n) v) k) 4 := by
    rw [← passes_add,show k+4=3+(k+1) by omega,passes_add _ 3,recover_flag,
      revise,probe,stage,stage,passes_add _ n]
    rfl
  dsimp only
  rw [u]
  exact ⟨b.selector,b.answer⟩

end Rule30.Twin.Dual.Chain
