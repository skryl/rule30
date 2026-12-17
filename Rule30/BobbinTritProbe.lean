import Rule30.BobbinTritFlow
import Rule30.ForwardLoomBobbinGearRead

/-! Three actual source positions per trit and sweep. The active
position emits the next active block, and the other two skip. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line tick table takeOne)
open Fifo (phase scan children)
set_option Elab.async false

def bit (d : Digit) (n : Nat) (k : Digit) := decide (d+clock n=k)
def test (s k : Digit) := 5*(if k<s then 1 else 0)+[1,0,3][k.val]!
def localAt (n : Nat) (k : Digit) := 5*(n/3)+test (clock n) k
def rule (k : Digit) : Fifo.Digit := [0,4,2][k.val]!
def rank (j i n : Nat) (k : Digit) := j+(width i n+localAt n k)

theorem encoded (d s k : Digit) :
    (tail d s)[test s k]?=some (decide (d+s=k)) ∧
    phase (4+test s k)=rule k ∧ Fifo.birth (rule k)=glyph (k+1) := by
  decide +revert

theorem inside (d : Digit) (n : Nat) (k : Digit) :
    (slot d n)[localAt n k]?=some (bit d n k) := by
  rw [slot,localAt,List.getElem?_append_right (by
    rw [copies.length,show Y.length=5 from rfl]
    omega),copies.length,show Y.length=5 from rfl,Nat.add_sub_cancel_left]
  exact (encoded d _ _).1

theorem position (l r : Tape) (d k : Digit) (n : Nat) :
    (layer (pack (l++d::r)) n)[width l.length n+localAt n k]?=some (bit d n k) := by
  have e : localAt n k<(slot d n).length := (List.getElem?_eq_some_iff.mp (inside d n k)).choose
  rw [pack,List.flatMap_append,←pack,List.flatMap_cons,triple,List.cons_append,
    layerAppend,layerCons,List.getElem?_append_right (by rw [packed];omega),
    packed,Nat.add_sub_cancel_left,List.getElem?_append_left e,inside]

theorem phaseAt {t : Nat} (h : phase t=4) (i n : Nat) (k : Digit) :
    phase (rank t i n k)=rule k := by
  have q : t%5=4 := congrArg Fin.val h
  have p := (encoded 0 (clock n) k).2.1
  rw [←p]
  apply Fin.ext
  unfold rank width localAt
  rw [Nat.mul_assoc]
  change (t+(5*((n+9)*i)+(5*(n/3)+test (clock n) k)))%5=(4+test (clock n) k)%5
  omega

def Write (x : Word) (t : Nat) (k : Digit) (b : Bool) :=
  phase t=rule k ∧ table source t=glyph (k+1) ∧
    ∃u,line source x t=b::u ∧ line source x (t+1)=u++(if b then glyph (k+1) else [])

theorem write {x : Word} {t : Nat} {k : Digit} {b : Bool}
    (q : phase t=rule k) (h : Fifo.Gear.field x t=some b) : Write x t k b := by
  have e : table source t=glyph (k+1) := by
    change Fifo.birth (phase t)=_
    rw [q,(encoded 0 0 _).2.2]
  unfold Fifo.Gear.field at h
  cases w : line source x t with
  | nil => rw [w] at h;contradiction
  | cons a u =>
    rw [w] at h
    rw [show a=b from Option.some.inj h] at w
    refine ⟨q,e,u,w,?_⟩
    rw [tick,w,e]
    cases b <;> simp [takeOne]

theorem steps {x : Word} {j : Nat} {l r : Tape} {d : Digit}
    (h : Placed x j (pack (l++d::r))) (n : Nat) (k : Digit) :
    Write x (rank (time j (pack (l++d::r)) n) l.length n k) k (bit d n k) := by
  have a := turn h n
  have p := position l r d k n
  obtain ⟨e,_⟩ := List.getElem?_eq_some_iff.mp p
  exact write (phaseAt a.1 _ _ _) ((Fifo.Gear.peek a.2 _ e).trans p)

theorem rotation (d : Digit) (n : Nat) (k : Digit) : bit d (n+1) (k+1)=bit d n k := by
  rw [bit,bit,clockNext]
  have u (s : Digit) : decide (d+(s+1)=k+1)=decide (d+s=k) := by decide +revert
  exact u _

theorem ternary (d : Digit) (n : Nat) :
    bit d (n+1) 1=(!(bit d n 1 || bit d n 2)) ∧ bit d (n+1) 2=bit d n 1 := by
  have e : bit d (n+1) 1=bit d n 0 := rotation d n 0
  rw [e]
  refine ⟨?_,rotation d n 1⟩
  have u (s : Digit) : decide (d+s=0)=(!(decide (d+s=1) || decide (d+s=2))) := by clear e n;decide +revert
  exact u _

end Rule30.ForwardLoom.Bobbin.Trit
