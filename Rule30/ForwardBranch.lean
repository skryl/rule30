import Rule30.ForwardProgram

/-!
An internal XOR gate can decide whether the allocator continues to
supply nonzero pairs. The ordinary transfer is already established.
Here the high cell of the 10 pair is cleared after the XOR, before
its next use. A single diagnostic change leads to a 00 output pair
with the same unconsumed stock, ready for ordinary execution again.
-/
namespace Rule30.Twin.Dual.Bank
open RingScan RingScan.Carry

def clear (x : Tape) (i : Nat) := replace (passes x 2) (i+32) false

def carried (x : Tape) (i j : Nat) : Triple :=
  ⟨state x j,state (scan x) j,state (clear x i) j⟩

def passBit (q : Triple) (b : Bool) (j : Nat) : Triple :=
  let a := q.x.next b
  let c := q.y.next a.bit
  ⟨a,c,q.z.next (if j=32 then false else c.bit)⟩

def trace (q : Triple) (w : Tape) : Nat → Triple
  | 0 => q
  | j+1 => passBit (trace q w j) (w j) j

def special : Triple := ⟨cold,hot,warm⟩

set_option maxHeartbeats 1200000 in
theorem routed (q : Triple) (u : Pair) : trace q (patch u low) 40=special := by
  rcases q with ⟨x,y,z⟩
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> cases x <;> cases y <;> cases z <;> decide +kernel

theorem response (q : Triple) :
    let w := word (compile rotate)
    Loop.walks special w 30=Loop.done ∧ Loop.walks q (output special w) 30=next zero := by
  rcases q with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> decide +kernel

theorem step (x : Tape) (i j : Nat) :
    carried x i (i+j+1)=passBit (carried x i (i+j)) (x (i+j)) j := by
  rw [carried,carried,state,state,state,passBit]
  have a : scan x (i+j)=((state x (i+j)).next (x (i+j))).bit := rfl
  have b : clear x i (i+j)=
      if j=32 then false else ((state (scan x) (i+j)).next (scan x (i+j))).bit := by
    rw [clear,replace]
    by_cases t : j=32
    · rw [if_pos (by omega),if_pos t]
    rw [if_neg (by omega),if_neg t]
    rfl
  rw [b,a]

theorem walk (x : Tape) (i : Nat) (w : Tape) (n : Nat)
    (u : ∀ j<n,x (i+j)=w j) :
    carried x i (i+n)=trace (carried x i i) w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,step,trace,ih (fun j h => u j (by omega)),u _ (by omega)]

variable {x t : Tape} {i : Nat}

theorem arrived (e : Entry x i low (attach (compile rotate) t)) :
    carried x i (i+40)=special := by
  obtain ⟨u,h⟩ := e.register
  exact (walk _ _ _ _ h).trans (routed _ _)

theorem word_route (e : Entry x i low (attach (compile rotate) t)) (j : Nat)
    (a : j≤30) :
    carried x i (i+40+j)=Loop.walks special (word (compile rotate)) j := by
  induction j with
  | zero => exact arrived e
  | succ j ih =>
    rw [← Nat.add_assoc,show i+40+j=i+(40+j) by omega,step]
    have z := ih (by omega)
    have y := e.data j (by omega)
    rw [Nat.add_assoc] at z y
    rw [z,y,Loop.walks,passBit]
    rw [if_neg (by omega)]
    rfl

theorem altered (e : Entry x i low (attach (compile rotate) t)) :
    track (scan (clear x i)) (i+70)=next zero ∧
    Loop.drop (scan (clear x i)) (i+70)=hand t := by
  have a (j : Nat) (h : j<30) :
      scan (clear x i) (i+40+j)=output special (word (compile rotate)) j := by
    have z := word_route e (j+1) (by omega)
    rw [← Nat.add_assoc] at z
    exact congrArg (fun q => q.z.bit) z
  have b : carried x i (i+70)=Loop.done := by
    rw [show i+70=i+40+30 by omega,word_route e _ (by decide)]
    exact (response empty).1
  have d : Loop.drop x (i+70)=Loop.prepare (hand t) := suffix_put (i:=i+40) (n:=30) e.rest
  have g := Loop.suffix (congrArg Triple.y b) (Loop.suffix (congrArg Triple.x b) d)
  have w : Loop.drop (clear x i) (i+70)=Loop.drop (scan (scan x)) (i+70) := by
    funext j
    rw [Loop.drop,Loop.drop,clear,replace,if_neg (by omega)]
    rfl
  refine ⟨?_,Loop.suffix (congrArg Triple.z b) (w.trans g)⟩
  rw [show i+70=i+40+30 by omega]
  exact (Loop.movement _ _ _ _ _ rfl a).trans (response _).2

theorem diverted (e : Entry x i low (attach (compile rotate) t)) :
    Entry (passes (clear x i) 4) (i+70) zero t := by
  obtain ⟨a,b⟩ := altered e
  have c := prefix_put b
  rw [show (4:Nat)=1+3 by decide,passes_add]
  refine ⟨⟨zero,?_⟩,restore ((Loop.movement _ _ _ _ _ a c).trans (release _)) (suffix_put b)⟩
  rw [label_self]
  exact fun j h => (reads a c j h).trans (emission _ ⟨j,h⟩)

end Rule30.Twin.Dual.Bank
