import Rule30.ForwardWallRoot
import Rule30.ForwardWallInput
import Rule30.ForwardWallRelay

/-!
A finite bank between blank exteriors or just one initial 1.
On a growing sequence of sweeps a new active controller appears
each time. Every earlier controller performs another conditional
write and reads the previous one. See FORWARD_WALL.md.
-/
namespace Rule30.ForwardWall
open RingScan

def rays (x : Row) (t : Nat) : Tape := fun j => run x t ((t:Int)-↑j)

def sample (x : Row) (t : Nat) (b : Slot) := strip (rays x t) b.base

theorem actual (x : Tape) (t : Nat) : rays (row x) t=steps x t := by
  rw [←run_eq]
  funext j
  simp [rays,atTime,Cascade.frame]

theorem measure (x : Tape) (t : Nat) (b : Slot) :
    sample (row x) t b=strip (steps x t) b.base := by rw [sample,actual]

/-- The unselected target is arbitrary. The read bit is compared
to the scratch bit just after the write, at the previous visit. -/
def Operation (x : Row) (r n : Nat) (b : Slot) (s : State) :=
  let t := visit r n b
  let v := visit r (n+1) b
  let changed := sample x (t+8) b
  let other := !s.address
  sweep r n≤t ∧ t<sweep r n+8 ∧ t+12<sweep r (n+1) ∧
  sample x t b=s.word ∧ (sample x (t+2) b).h.a=other ∧
  changed.p.get s.address=(!s.p.get s.address) ∧ changed.p.get other=s.p.get other ∧
  changed=s.next.word ∧ sample x v b=changed ∧
  sample x (t+12) b=sample x (v+4) b ∧
  (sample x (v+4) b).p.scratch s.next.port=
    (changed.p.scratch s.next.port ^^ (changed.p.get s.address ^^ s.next.mask))

variable {x : Tape} {r n : Nat} {b : Slot}

theorem Active.operation (a : Active x r n b) :
    Operation (row x) r n b (memory x r n b) := by
  simp only [Operation,measure]
  refine ⟨a.times.1,a.times.2.1,a.times.2.2,a.read,?_,?_,?_,a.write,a.kept,a.early,a.use⟩
  · rw [a.window (by decide)]
    exact (State.physical _).1
  · rw [a.write]
    exact (State.write _).1
  rw [a.write]
  exact (State.write _).2

theorem Active.always (a : Active x r n b) (k : Nat) :
    Operation (row x) r (n+k) b ((memory x r n b).advance k) := by
  rw [←a.future]
  exact (a.later (Nat.le_add_right _ _)).operation

/-- Every nonempty finite seed supplies an unbounded family. The
location and phase are computed from the row at the birth of that slot. -/
theorem automatic (h : Edge x r) :
    (∀ i k, i<k → (added x r i).base+198<(added x r k).base) ∧
    (∀ i, r+200+i<(added x r i).base) ∧
    ∀ i k, Operation (row x) r (i+1+k) (added x r i)
      ((memory x r (i+1) (added x r i)).advance k) := by
  refine ⟨fun _ _ e => disjoint h e,?_,fun i k => (grows h i).2.always k⟩
  intro i
  induction i with
  | zero => exact (grows h 0).1
  | succ i ih => have := disjoint h (show i<i+1 by omega); omega

/-- Flip just the site that has been written. The selected read reverses
on the next sweep, and all earlier rays are unaffected at all times.
Coordinates on the comparison row have been translated by the edit date. -/
theorem Active.single_site (a : Active x r n b) :
    let s := memory x r n b
    let t := visit r n b+8
    let k := target b.base s.address
    let y := row (flipSite (steps x t) k)
    (∀ j, y j=if j= -(k:Int) then !(run (row x) t (j+↑t)) else run (row x) t (j+↑t)) ∧
    (∀ u i, i<k → rays y u i=rays (row x) (t+u) i) ∧
    (sample y (gap r n+4) b).p.scratch s.next.port=
      (!(sample (row x) (visit r (n+1) b+4) b).p.scratch s.next.port) := by
  dsimp only
  refine ⟨one_site _ _ _,?_,?_⟩
  · intro u i h
    rw [actual,actual,steps_add x (visit r n b+8) u]
    exact ((earlier _ h).time u) i (Nat.le_refl _)
  rw [measure,measure,a.older.window (by decide),a.next,(State.physical _).2.1]
  exact a.changed.2.1

def bank (count : Nat) (p : Nat → State) (i : Nat) :=
  if i<count then installed i else added (setup count p) (200*count) (i-count)

variable (count : Nat) (p : Nat → State)

theorem allocated (n i : Nat) (h : i<count+n) :
    Active (setup count p) (200*count) n (bank count p i) := by
  unfold bank
  split
  · exact present _ _ ‹_›
  exact retained (limit _ _) (by omega)

theorem spaced {i j : Nat} (h : i<j) :
    (bank count p i).base+198<(bank count p j).base := by
  unfold bank
  split
  · rename_i e
    split
    · exact separated h
    exact (present _ _ e).far (limit _ _)
  split
  · omega
  exact disjoint (limit _ _) (by omega)

theorem machine (n : Nat) :
    let x := setup count p
    let r := 200*count
    (∀ j, j< -(r:Int) ∨ 0<j → row x j=false) ∧
    (∀ i j, i<j → (bank count p i).base+198<(bank count p j).base) ∧
    (∀ i<count, memory x r n (bank count p i)=(p i).advance n) ∧
    ∀ i<count+n, ∀ k, Operation (row x) r (n+k) (bank count p i)
      ((memory x r n (bank count p i)).advance k) := by
  dsimp only
  refine ⟨?_,fun _ _ h => spaced count p h,?_,fun i h k => (allocated count p n i h).always k⟩
  · intro j h
    rcases h with h|h
    · rw [row,if_neg (by omega)]
      exact (limit _ _).after _ (by omega)
    exact blank _ _ h
  intro i h
  rw [bank,if_pos h,program _ _ h]

end Rule30.ForwardWall
