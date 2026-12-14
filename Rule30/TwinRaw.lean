import Rule30.TwinBlock
import Rule30.TwinGrid

/-! All operands, both copies and the resulting accumulator as raw bits. -/
namespace Rule30.Twin
open RingScan

variable {n k i : Nat} (p : Program) (t : Masks) (v : Bool)

theorem entering (n k : Nat) (h : k≤n) :
    current p t n v (index k)=ready (carry p t v k) := by
  induction k with
  | zero => exact (first_carrier p t v n (Nat.le_refl 7)).trans (leading v)
  | succ k ih =>
    rw [next_index,block_read _ _ _ (by omega) (by decide) (ih (by omega)),
      repeatable,carry]

theorem local_read (h : k<n) (a : i<42) :
    let r := read (p k) (t k) (carry p t v k) (i+1)
    scan (seed p n v) (index k+i)=r.x.bit ∧
    scan (one p t n v) (index k+i)=r.y.bit ∧
    scan (two p t n v) (index k+i)=r.z.bit := by
  have b := block_read p t v h (show i+1≤42 by omega) (entering p t v n k (by omega))
  dsimp only
  rw [← b,← Nat.add_assoc]
  exact ⟨rfl,rfl,rfl⟩

structure Report (x y z : Tape) (k : Nat) (op : Op) (u : Mask) (s : Bool) : Prop where
  firstA : x (index k)=(!op.a)
  secondA : y (index k)=(!op.a)
  thirdA : z (index k)=(!op.a ^^ s)
  xorB : x (index k+7)=op.diff
  copied : x (index k+19)=op.diff
  operand : x (index k+20)=op.diff
  equalB : y (index k+7)=(!u.first)
  branch : y (index k+26)=(!(op.diff || u.copy))
  intermediate : z (index k+29)=main op u s
  output : z (index k+41)=result op u s

theorem report (h : k<n) :
    Report (scan (seed p n v)) (scan (one p t n v)) (scan (two p t n v))
      k (p k) (t k) (carry p t v k) := by
  have a := local_read p t v h (show 0<42 by decide)
  have b := local_read p t v h (show 7<42 by decide)
  have c := local_read p t v h (show 19<42 by decide)
  have d := local_read p t v h (show 20<42 by decide)
  have e := local_read p t v h (show 26<42 by decide)
  have f := local_read p t v h (show 29<42 by decide)
  have g := local_read p t v h (show 41<42 by decide)
  have i := first (p k) (t k) (carry p t v k)
  have j := operand (p k) (t k) (carry p t v k)
  have l := copies (p k) (t k) (carry p t v k)
  refine ⟨a.1.trans i.1,a.2.1.trans i.2.1,a.2.2.trans i.2.2,b.1.trans j.1,
    c.1.trans l.1,d.1.trans l.2.1,b.2.1.trans j.2,e.2.1.trans l.2.2,?_,?_⟩
  · rw [f.2.2,show 29+1=30 by rfl,third,visible]
  rw [g.2.2,show 41+1=42 by rfl,repeatable,visible]

end Rule30.Twin
