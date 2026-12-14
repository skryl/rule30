import Rule30.QuickLibraryChainBridge

/-!
An observer of the compiled row. It starts at tick zero and never
needs the chosen visit number, the desired data or the end time.
The current raw bit determines which phase class to follow. These
calculations specify sites to observe. They do not drive Rule 30.
-/
namespace Rule30.Quick.Seven.Library.Chain
open Braid

structure Cursor where
  stage : Stage
  tick : Nat
  deriving DecidableEq, Repr

namespace Cursor

def start : Cursor := ⟨root,0⟩

def address (c : Cursor) (x : Row) := moving x c.tick (c.stage.input base)

def fire (c : Cursor) := c.tick+(c.stage.rule base).delay

def datum (c : Cursor) (x : Row) := moving x c.fire (c.stage.output base)

def word (c : Cursor) (x : Row) (i : Nat) :=
  moving x c.tick (ray base (c.stage.level+i))

def next (c : Cursor) (x : Row) : Cursor :=
  ⟨c.stage.child base (c.address x),c.fire+1⟩

def path (c : Cursor) (x : Row) : Nat → Cursor
  | 0 => c
  | i+1 => (c.path x i).next x

def samples (c : Cursor) (x : Row) : Nat → List Bool
  | 0 => []
  | i+1 => c.datum x::(c.next x).samples x i

def atVisit (m : Nat) (v : Visit) : Cursor := ⟨v.stage,v.launch-root.load m⟩

variable {m : Nat} {v : Visit}

theorem address_eq (le : root.load m≤v.launch) :
    (atVisit m v).address (prepared m)=v.address base := by
  change moving (prepared m) (v.launch-root.load m) (v.stage.input base)=_
  rw [prepared,←moving_add,Nat.add_sub_of_le le]
  rfl

theorem fire_eq (le : root.load m≤v.launch) :
    (atVisit m v).fire=v.stage.fire base v.number-root.load m := by
  change v.launch-root.load m+(v.stage.rule base).delay=_
  rw [Stage.fires]
  unfold Visit.launch at le ⊢
  omega

theorem datum_eq (le : root.load m≤v.launch) :
    (atVisit m v).datum (prepared m)=v.stage.datum base v.number := by
  have e := Nat.le_trans le (v.stage.order available v.number).1
  rw [datum,fire_eq le,prepared,←moving_add,Nat.add_sub_of_le e]
  rfl

theorem word_eq (le : root.load m≤v.launch) :
    (atVisit m v).word (prepared m)=v.word base := by
  funext i
  change moving (prepared m) (v.launch-root.load m) (ray base (v.stage.level+i))=_
  rw [prepared,←moving_add,Nat.add_sub_of_le le]
  rfl

theorem next_eq (le : root.load m≤v.launch) :
    (atVisit m v).next (prepared m)=atVisit m (v.advance base) := by
  have e := Nat.le_trans le (v.stage.order available v.number).1
  rw [next,address_eq le,fire_eq le,atVisit,atVisit,(v.progression available).1,
    show v.stage.fire base v.number+1-root.load m=v.stage.fire base v.number-root.load m+1
      by omega]
  rfl

theorem path_eq (le : root.load m≤v.launch) (i : Nat) :
    (atVisit m v).path (prepared m) i=atVisit m (v.path base i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have u := v.later available i
    rw [path,ih,next_eq (by omega),Visit.path]

theorem samples_eq (le : root.load m≤v.launch) (i : Nat) :
    (atVisit m v).samples (prepared m) i=v.operands base i := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih =>
    have u := (v.progression available).2.1
    rw [samples,datum_eq le,next_eq le,ih (by omega),Visit.operands]

private theorem begin (m : Nat) : start=atVisit m ⟨root,m⟩ := by
  change start=⟨root,root.load m-root.load m⟩
  rw [Nat.sub_self]
  rfl

theorem compiler (a : Bool) (u tail : List Bool) :
    let x := Braid.machine.row (compile a u tail)
    start.address x=a ∧ start.samples x u.length=u ∧
      ∀ i<tail.length, (start.path x u.length).word x (i+1)=tail[i]?.getD false := by
  let m := root.request base a tail 0 u
  let v : Visit := ⟨root,m⟩
  have le : root.load m≤v.launch := Nat.le_refl _
  have h := root.program available a tail 0 u
  simp only [compile,encoded]
  rw [begin m,address_eq le,samples_eq le,path_eq le,
    word_eq (show root.load m≤(v.path base u.length).launch from
      Nat.le_trans (Nat.le_add_right v.launch _) (v.later available _))]
  exact h

theorem running (m i : Nat) :
    let x := prepared m
    let c := start.path x i
    let z := c.next x
    i≤c.tick ∧ z.tick>c.tick ∧ c.stage.input base≤root.input base-↑i ∧
      z.address x=(c.datum x ^^ (c.stage.rule base).issue (c.address x)) ∧
      z.word x=c.stage.send base (c.word x) ∧
      ∀ j, c.word x (j+1)=c.stage.restore base (c.address x) (z.word x) j := by
  let v : Visit := ⟨root,m⟩
  let w := v.path base i
  have lo : root.load m≤v.launch := Nat.le_refl _
  have l : root.load m+i≤w.launch := v.later available i
  have h : root.load m≤w.launch := by omega
  have t := (w.progression available).2.1
  have g : root.load m≤(w.advance base).launch := by omega
  simp only
  rw [begin m,path_eq lo,next_eq h,address_eq g,datum_eq h,address_eq h,
    word_eq g,word_eq h]
  refine ⟨?_,?_,v.unbounded available i,(w.progression available).2.2,
    funext (fun j => (w.stage.forward available w.number j).symm),?_⟩
  · change i≤w.launch-root.load m
    omega
  · change w.launch-root.load m<(w.advance base).launch-root.load m
    omega
  intro j
  have e : (w.advance base).word base=w.stage.send base (w.word base) :=
    funext (fun j => (w.stage.forward available w.number j).symm)
  rw [e]
  exact (w.stage.backward available w.number j).symm

end Cursor

/-- The analysis by nested clocks eventually follows visit zero.
This statement does not assert that the later raw cells are zero. -/
theorem Visit.shrinks (v : Visit) (x : Row) (i : Nat) :
    (v.path x i).number≤v.number-i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    change (v.path x i).number/2≤v.number-(i+1)
    omega

end Rule30.Quick.Seven.Library.Chain
