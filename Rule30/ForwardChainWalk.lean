import Rule30.ForwardChainCore

/-!
A five-scan window on an arbitrary tape. The fifth scan may receive
one changed bit. Its input at that position is tracked separately
from the unedited first four scans.
-/
namespace Rule30.Twin.Dual.Chain
open RingScan RingScan.Carry

def cursor (x y : Tape) (i : Nat) : Five :=
  ⟨state x i,state (scan x) i,state (passes x 2) i,state (passes x 3) i,state y i⟩

def along (x : Tape) := cursor x (passes x 4)

theorem advance (x y : Tape) (i : Nat) (h : y i=passes x 4 i) :
    cursor x y (i+1)=(cursor x y i).next (x i) := by
  rw [cursor,state,state,state,state,state,h]
  rfl

theorem traverse (x y : Tape) (i n : Nat) (q : Five) (a : cursor x y i=q)
    (w : Tape) (b : ∀ j<n,x (i+j)=w j) (h : ∀ j<n,y (i+j)=passes x 4 (i+j)) :
    cursor x y (i+n)=walk q w n := by
  induction n with
  | zero => exact a
  | succ n ih =>
    rw [← Nat.add_assoc,advance _ _ _ (h n (by omega)),
      ih (fun j u => b j (by omega)) (fun j u => h j (by omega)),b n (by omega),walk]

theorem regular (x : Tape) (i n : Nat) (q : Five) (a : along x i=q)
    (w : Tape) (b : ∀ j<n,x (i+j)=w j) : along x (i+n)=walk q w n :=
  traverse _ _ _ _ _ a _ b (fun _ _ => rfl)

theorem initial {x : Tape} {s : Bool} (a : ∀ j<6,x j=marker s j) :
    ∃ u,along x 6=enter s u := by
  obtain ⟨u,e⟩ := boot s
  refine ⟨u,?_⟩
  exact (regular x 0 6 ⟨cold,cold,cold,cold,cold⟩ rfl (marker s)
    (fun j h => by rw [Nat.zero_add,a j h])).trans e

structure Block (x : Tape) (i g : Nat) (d : Cell) (s : Bool) : Prop where
  start : ∃ u,along x i=enter s u
  word : ∀ j<stride g,x (i+j)=code d g j

variable {x y : Tape} {i g : Nat} {d : Cell} {s : Bool}

theorem Block.first (b : Block x i g d s) (j : Nat) (h : j<71) :
    x (i+j)=head d j := by
  rw [b.word _ (by unfold stride;omega),code,put,if_pos h]

theorem Block.data_bits (b : Block x i g d s) : read x i=d := by
  rw [read,show x i=head d 0 from b.first 0 (by decide),b.first _ (by decide),
    b.first _ (by decide),b.first _ (by decide)]
  rfl

theorem Block.gate (b : Block x i g d s) :
    passes x 1 (i+8)=d.left ∧ passes x 1 (i+34)=d.right ∧
    passes x 4 (i+4)=s ∧ passes x 4 (i+57)=d.eval s ∧
    along x (i+71)=wire (d.eval s) cold := by
  obtain ⟨u,t⟩ := b.start
  have p (j : Nat) (h : j≤71) : along x (i+j)=walk (enter s u) (head d) j :=
    regular _ _ _ _ t _ (fun k a => b.first k (by omega))
  have e := circuit d s u
  dsimp only at e
  rw [← p _ (by decide),← p _ (by decide),← p _ (by decide),← p _ (by decide),
    ← p _ (by decide)] at e
  exact e

theorem Block.zeroes (b : Block x i g d s) (j : Nat) (h : j≤3*g) :
    x (i+71+j)=false := by
  rw [Nat.add_assoc,b.word _ (by unfold stride;omega),code,put,if_neg (by omega),
    Nat.add_sub_cancel_left,put,if_pos (by omega)]
  rfl

theorem Block.end_bits (b : Block x i g d s) (j : Nat) (h : j<17) :
    x (i+72+3*g+j)=ender j := by
  rw [show i+72+3*g+j=i+(72+3*g+j) by omega,b.word _ (by unfold stride;omega),
    code,put,if_neg (by omega),put,if_neg (by omega),show 72+3*g+j-71-(1+3*g)=j by omega]

theorem Block.signal (b : Block x i g d s) :
    passes x 4 (i+71)=d.eval s ∧ state (passes x 4) (i+71)=cold := by
  have a := b.gate.2.2.2.2
  have t := congrArg Five.u a
  have e := advance x (passes x 4) (i+71) rfl
  rw [show cursor x (passes x 4) (i+71)=wire (d.eval s) cold from a,
    show x (i+71)=false from b.zeroes _ (Nat.zero_le _)] at e
  refine ⟨(congrArg (fun q => q.w.bit) e).trans ?_,t⟩
  cases d.eval s <;> rfl

theorem Block.enter_line (b : Block x i g d s) (v : Bool) :
    cursor x (replace (passes x 4) (i+71) v) (i+72)=wire (d.eval s) (level v) := by
  let y := replace (passes x 4) (i+71) v
  have same (k : Nat) (h : k≤i+71) : state y k=state (passes x 4) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [state,state,ih (by omega),show y k=passes x 4 k from if_neg (by omega)]
  have e := advance x (passes x 4) (i+71) rfl
  rw [show cursor x (passes x 4) (i+71)=wire (d.eval s) cold from b.gate.2.2.2.2,
    show x (i+71)=false from b.zeroes _ (Nat.zero_le _)] at e
  have last : state y (i+72)=level v := by
    rw [show i+72=i+71+1 by omega,state,same _ (by omega),b.signal.2,
      show y (i+71)=v from if_pos rfl]
    cases v <;> rfl
  change cursor x y (i+72)=_
  rw [cursor,last]
  have f := congrArg (fun q => Five.mk q.x q.y q.z q.w (level v)) e
  exact f.trans (by cases d.eval s <;> rfl)

theorem Block.line (b : Block x i g d s) (v : Bool) (k : Nat) (h : k≤g) :
    cursor x (replace (passes x 4) (i+71) v) (i+72+3*k)=wire (d.eval s) (level v) := by
  induction k with
  | zero => exact b.enter_line v
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    refine (traverse _ _ _ _ _ (ih (by omega)) dark ?_ ?_).trans (travel _ _)
    · intro j _
      rw [show i+72+3*k+j=i+71+(1+3*k+j) by omega,b.zeroes _ (by omega)]
      rfl
    intro j _
    rw [replace,if_neg (by omega)]

theorem Block.received (b : Block x i g d s) (v : Bool) (k : Nat) (h : k≤g) :
    scan (replace (passes x 4) (i+71) v) (i+71+3*k)=v := by
  have t := congrArg (fun q => q.u.bit) (b.line v k h)
  rw [show i+72+3*k=i+71+3*k+1 by omega] at t
  exact t.trans (by cases v <;> rfl)

theorem Block.finish (b : Block x i g d s) (v : Bool) :
    cursor x (replace (passes x 4) (i+71) v) (i+stride g)=sent v := by
  rw [show i+stride g=i+72+3*g+17 by unfold stride;omega]
  refine (traverse _ _ _ _ _ (b.line v g (Nat.le_refl _)) ender b.end_bits ?_).trans (route _ _)
  intro j _
  rw [replace,if_neg (by omega)]

end Rule30.Twin.Dual.Chain
