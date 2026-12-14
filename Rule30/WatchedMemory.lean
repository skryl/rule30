import Rule30.WatchedPass

/-!
The terminal one of a nonempty word advances four positions per pass.
All data can be recovered, even after the comparison bit is discarded.
-/
namespace Rule30.Watched

def Short (x n : Nat) := ∀ i≥n, x.testBit i=false
def Top (x n : Nat) := x.testBit n=true ∧ Short x (n+1)

variable {n x w i : Nat}

theorem short (x : Nat) : Short x (x.log2+1) := by
  intro i hi
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) hi))

theorem Short.pad (h : Short x n) : Short (x <<< 1) (n+1) := by
  intro i hi
  simp [Nat.testBit_shiftLeft,h (i-1) (by omega)]

theorem Short.tick (h : Short x n) (c : Bool) :
    Short (Watched.tick c x) (n+1) := by
  intro i hi
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1,by omega⟩
  rw [tick_next,h _ (by omega),h _ (by omega),h _ (by omega)]
  rfl

theorem Top.tick (h : Top x i) (c : Bool) : Top (Watched.tick c x) (i+1) := by
  refine ⟨?_,h.2.tick _⟩
  rw [tick_next,h.1,h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem Top.pad (h : Top w n) : Top (w <<< 1) (n+1) :=
  ⟨by simp [Nat.testBit_shiftLeft,h.1],h.2.pad⟩

theorem Top.drop (h : Top w (n+1)) : Top (w >>> 1) n := by
  constructor
  · rw [Nat.testBit_shiftRight,Nat.add_comm]
    exact h.1
  intro j hj
  rw [Nat.testBit_shiftRight,h.2 _ (by omega)]

theorem Top.next (h : Top w n) : Top (Watched.next w) (n+4) :=
  ((((h.pad.tick false).tick true).tick true).tick true).drop

theorem Top.grows (h : Top w n) (k : Nat) : Top (word w k) (n+4*k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [succ,Nat.mul_succ,← Nat.add_assoc];exact ih.next

/-- The farthest 1 is an actual site of the orbit. -/
theorem edge_grows (h : Top w n) {k : Nat} (e : live w k) :
    run (row w) (4*k) (2+↑(n+4*k))=true ∧
      ∀ i>n+4*k, run (row w) (4*k) (2+↑i)=false := by
  rw [orbit e,read]
  exact ⟨(h.grows k).1,fun i hi => (read _ _).trans ((h.grows k).2 _ hi)⟩

/-- A right-to-left inverse. The low bit of the result and the left
control c are unnecessary when recovering the previous word. -/
def peel (y : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let z := peel y n
    (y >>> 1) ^^^ ((z >>> 1) ||| (z >>> 2))

def Copy (y z : Nat) := ∀ i : Nat, y.testBit (i+1)=z.testBit (i+1)

private theorem exact_part {x y b : Nat} {c : Bool}
    (a : Copy y (tick c x)) (h : Short x b) (n i : Nat) (hi : b≤n+i) :
    (peel y n).testBit i=x.testBit i := by
  induction n generalizing i with
  | zero => simp [peel,h i (by omega)]
  | succ n ih =>
    simp only [peel,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
      show 1+i=i+1 by omega,show 2+i=i+2 by omega]
    rw [a,tick_next,ih _ (by omega),ih _ (by omega)]
    simp [localRule,Bool.xor_assoc]

theorem peel_sound {y b : Nat} {c : Bool}
    (a : Copy y (tick c x)) (h : Short x b) : peel y b=x :=
  Nat.eq_of_testBit_eq fun i => exact_part a h b i (by omega)

def undo (b x : Nat) :=
  let y3 := peel (x <<< 1) (b+4)
  let y2 := peel y3 (b+3)
  let y1 := peel y2 (b+2)
  peel y1 (b+1) >>> 1

theorem undo_sound (h : Short w n) : undo n (next w)=w := by
  have a : Copy (next w <<< 1) (pass w) := by
    intro i
    simp [next,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,show 1+i=i+1 by omega]
  unfold pass at a
  dsimp only [undo]
  rw [peel_sound a (((h.pad.tick false).tick true).tick true),
    peel_sound (c:=true) (fun _ => rfl) ((h.pad.tick false).tick true),
    peel_sound (c:=true) (fun _ => rfl) (h.pad.tick false),
    peel_sound (c:=false) (fun _ => rfl) h.pad]
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_shiftRight,Nat.testBit_shiftLeft,show 1+i=i+1 by omega]

def rewind (b : Nat) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => rewind b k (undo (b+4*k) x)

theorem rewind_sound (h : Top w n) (k : Nat) :
    rewind (n+1) k (word w k)=w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rewind,succ,show n+1+4*k=n+4*k+1 by omega,undo_sound (h.grows k).2,ih]

theorem faithful {x y : Nat} (k : Nat) (e : word x k=word y k) : x=y := by
  induction k with
  | zero => exact e
  | succ k ih =>
    rw [succ,succ] at e
    let a := word x k
    let b := word y k
    let n := a.log2+b.log2+1
    have l : Short a n := fun i hi => short a i (by unfold n at hi;omega)
    have r : Short b n := fun i hi => short b i (by unfold n at hi;omega)
    apply ih
    exact (undo_sound l).symm.trans ((congrArg (undo n) e).trans (undo_sound r))

end Rule30.Watched
