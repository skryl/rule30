import Rule30.ForwardWallIsolated

/-!
A growing clock independent of the data. On each sweep all previous
controllers advance one operation, including the wrap from phase seven
to zero. A new controller is available on every nonempty finite seed.
-/
namespace Rule30.ForwardWall
open RingScan

def width (r : Nat) : Nat → Nat
  | 0 => r
  | n+1 => size (width r n)

def start (r : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => start r n+jump (width r n)

def sweep (r n : Nat) := start r n+phase n

def visit (r n : Nat) (b : Slot) := sweep r n+b.delay

def baseRow (x : Tape) (r n : Nat) := steps x (start r n)

def memory (x : Tape) (r n : Nat) (b : Slot) :=
  (b.anchor (baseRow x r n)).advance n

structure Active (x : Tape) (r n : Nat) (b : Slot) : Prop where
  bound : b.base≤width r n+1
  running : Block (baseRow x r n) b

def added (x : Tape) (r n : Nat) :=
  let y := baseRow x r (n+1)
  locate y (boundary y (width r n))

variable {x : Tape} {r n m i k : Nat} {b : Slot}

theorem width_step (r n : Nat) : width r n+200<width r (n+1) := bigger _

theorem width_le (r : Nat) (e : n≤m) : width r n≤width r m := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j h ih => change width r n≤width r (j+1); have := width_step r j; omega

theorem interval (r n : Nat) : sweep r n+100<sweep r (n+1) := by
  have := large (width r n)
  have := short n
  unfold sweep
  rw [start]
  omega

theorem order (r : Nat) (e : n<m) : sweep r n+100<sweep r m := by
  induction e with
  | refl => exact interval _ _
  | @step j h ih => change sweep r n+100<sweep r (j+1); have := interval r j;omega

theorem next_base (x : Tape) (r n : Nat) :
    baseRow x r (n+1)=steps (baseRow x r n) (jump (width r n)) := by
  rw [baseRow,start,steps_add]
  rfl

theorem Edge.at_base (h : Edge x r) (n : Nat) : Edge (baseRow x r n) (width r n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [next_base,width]
    exact ih.march _

theorem grows (h : Edge x r) (n : Nat) :
    width r n+200<(added x r n).base ∧ Active x r (n+1) (added x r n) := by
  unfold added
  apply And.intro
  · rw [next_base]
    dsimp only [locate]
    exact (h.at_base n).generated.1
  constructor
  · rw [next_base,width]
    dsimp only [locate]
    exact (h.at_base n).generated.2.1
  rw [next_base]
  exact (h.at_base n).generated.2.2

theorem Active.agree (a : Active x r n b) :
    Through (baseRow x r (n+1)) (baseRow x r n) (b.base+9) := by
  have := a.bound
  rw [next_base]
  exact fun _ h => stable _ _ (by omega)

theorem Active.older (a : Active x r n b) : Active x r (n+1) b := by
  have := a.bound
  have := width_step r n
  exact ⟨by omega,a.running.copy a.agree⟩

theorem Active.later (a : Active x r n b) (h : n≤m) : Active x r m b := by
  induction h with
  | refl => exact a
  | step _ ih => exact ih.older

theorem retained (h : Edge x r) (e : i<n) : Active x r n (added x r i) :=
  (grows h i).2.later e

theorem Active.far (a : Active x r n b) (h : Edge x r) :
    b.base+198<(added x r n).base := by
  have := a.bound
  have := (grows h n).1
  omega

theorem disjoint (h : Edge x r) (e : i<k) :
    (added x r i).base+198<(added x r k).base :=
  (retained h e).far h

theorem Active.times (a : Active x r n b) :
    sweep r n≤visit r n b ∧ visit r n b<sweep r n+8 ∧
    visit r n b+12<sweep r (n+1) := by
  have := interval r n
  have := a.running.lane
  unfold visit
  omega

theorem Active.next (a : Active x r n b) :
    memory x r (n+1) b=(memory x r n b).next := by
  rw [memory,State.advance,Block.same a.agree]
  rfl

theorem Active.future (a : Active x r n b) (k : Nat) :
    memory x r (n+k) b=(memory x r n b).advance k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,(a.later (Nat.le_add_right n k)).next,ih,State.advance]

theorem Active.read (a : Active x r n b) :
    strip (steps x (visit r n b)) b.base=(memory x r n b).word := by
  rw [visit,sweep,Nat.add_assoc,steps_add]
  exact a.running.sample n

theorem Active.drive (a : Active x r n b) : Drive (steps x (visit r n b)) b.base 16 := by
  have := short n
  have := a.running.lane
  rw [visit,sweep,Nat.add_assoc,steps_add]
  exact a.running.drive.start (by omega)

theorem Active.window (a : Active x r n b) {t : Nat} (l : t≤16) :
    strip (steps x (visit r n b+t)) b.base=(memory x r n b).word.after t := by
  rw [steps_add,a.drive.law l,a.read]

theorem Active.write (a : Active x r n b) :
    strip (steps x (visit r n b+8)) b.base=(memory x r n b).next.word := by
  rw [a.window (by decide)]
  exact (State.physical _).2.2

theorem Active.kept (a : Active x r n b) :
    strip (steps x (visit r (n+1) b)) b.base=strip (steps x (visit r n b+8)) b.base := by
  rw [a.older.read,a.next,a.write]

theorem Active.use (a : Active x r n b) :
    let s := memory x r n b
    let after := strip (steps x (visit r n b+8)) b.base
    let later := strip (steps x (visit r (n+1) b+4)) b.base
    later.p.scratch s.next.port=(after.p.scratch s.next.port ^^
      (after.p.get s.address ^^ s.next.mask)) := by
  dsimp only
  rw [a.older.window (by decide),a.next,a.write,(State.physical _).2.1,State.used]
  rfl

theorem Active.early (a : Active x r n b) :
    strip (steps x (visit r n b+12)) b.base=strip (steps x (visit r (n+1) b+4)) b.base := by
  rw [a.window (by decide),a.older.window (by decide),a.next,show 12=8+4 by rfl,
    Word.add,(State.physical _).2.2]

end Rule30.ForwardWall
