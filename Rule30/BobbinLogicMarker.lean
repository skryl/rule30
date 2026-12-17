import Rule30.BobbinLogicShift
import Rule30.BobbinLogicBurst

/-! A fixed burst of long writes followed by a long run and one
contrasting letter. Reading the output at an arbitrary raw command
does not allow a bounded number of five-rule pops on this family. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Burst
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Action (rep)
set_option Elab.async false

private theorem compare {x y m a b k : Nat} (room : k+b≤m)
    (h : a+(m+1)*x≤b+(m+1)*y+k) : x≤y := by
  apply Nat.le_of_not_gt
  intro l
  have v := Nat.mul_le_mul_left (m+1) l
  rw [Nat.mul_succ] at v
  omega

/-- With enough false letters still in front of the last true
letter, the formats have the same length per letter. The marker
limits how many letters could already have been consumed. -/
theorem bound (a x y b c z d : Tape) (n m k : Nat) (diff : x≠y)
    (same : x.length=y.length) (budget : a.length+b.length<n)
    (writes : z.length+4*(n*z.length)≤d.length)
    (hit : Shift (a++rep y n++rep x (m+1)++y++b) (c++rep z (m+1)++d) k) :
    m<k+(a.length+n*x.length+x.length+b.length+c.length+d.length) := by
  apply Nat.lt_of_not_ge
  intro room
  have short := hit.short
  have long := hit.long
  simp only [List.length_append,span,←same] at short long
  have rate : x.length=z.length := by
    apply Nat.le_antisymm
    · exact compare (m:=m) (k:=k) (a:=0) (b:=c.length+d.length) (by omega) (by omega)
    exact compare (m:=m) (k:=k) (a:=0) (b:=a.length+n*x.length+x.length+b.length)
      (by omega) (by omega)
  have q := alignment (a++rep y n) x y b c z d m k diff same rate (by omega) hit
  rw [List.length_append,span,←same] at q
  rw [←rate] at writes long
  have live : 0<x.length := by
    apply Nat.pos_of_ne_zero
    intro e
    exact diff ((List.eq_nil_of_length_eq_zero e).trans
      (List.eq_nil_of_length_eq_zero (same.symm.trans e)).symm)
  have amount := Nat.le_trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right (a.length+b.length) live) x.length)
    (Nat.le_of_eq (Nat.succ_mul (a.length+b.length) x.length).symm)
  have := Nat.le_trans amount (Nat.mul_le_mul_right x.length budget)
  omega

def mark (c : Layout) (b : Bool) := c.code (Weave.letter b)

theorem equal (c : Layout) : (mark c false).length=(mark c true).length := by
  simp [mark,Layout.code,Weave.letter]
  omega

theorem apart (c : Layout) (e : c.distinct) : mark c false≠mark c true := by
  intro h
  have f (b : Bool) : Weave.letter b=[!b,b]++[false,false,false,false,false,false] :=
    by cases b <;> rfl
  rw [mark,mark,f,f,Layout.join,Layout.join] at h
  apply e
  simpa [Layout.code] using List.append_cancel_right h

theorem production (c : Layout) (P : Word) :
    P.length*(mark c false).length≤(c.code (Shape.long P)).length := by
  induction P with
  | nil => simp
  | cons b P ih =>
    rw [List.length_cons,Nat.succ_mul,Shape.long,List.flatMap_cons,List.append_assoc,
      Layout.join,List.length_append,←Shape.long]
    have e : (c.code (Shape.bit b)).length=(mark c false).length := by
      cases b <;> simp [Shape.bit,mark,Layout.code,Weave.letter] <;> omega
    omega

def rear (c : Layout) (P : Word) (n : Nat) :=
  mark c true++rep (c.code (Shape.long P)) n++c.right

theorem enough (c : Layout) (P : Word) (n : Nat) (h : 4≤P.length) :
    (mark c false).length+4*(n*(mark c false).length)≤(rear c P n).length := by
  have u := Nat.mul_le_mul_left n (Nat.le_trans (Nat.mul_le_mul_right
    (mark c false).length h) (production c P))
  rw [Nat.mul_left_comm n 4] at u
  rw [rear,List.length_append,List.length_append,span,←equal]
  omega

/-- This overhead depends on the formats and the number of long
writes. It is independent of the length m of the following run. -/
def overhead (c d : Layout) (P : Word) (n : Nat) :=
  c.left.length+n*(mark c false).length+(mark c false).length+c.right.length+
    d.left.length+(rear d P n).length

theorem delay (c d : Layout) (P : Word) (n m k : Nat)
    (e : c.distinct) (size : 4≤P.length) (a : c.left.length+c.right.length<n)
    (hit : Shift (c.load (start P n m).tape).ones (d.load (stop P n m).tape).ones k) :
    m<k+overhead c d P n := by
  apply bound c.left (mark c false) (mark c true) c.right d.left (mark d false)
    (rear d P n) n m k (apart _ e) (equal _) a (enough _ _ _ size)
  rw [initial,stop,field] at hit
  simpa only [Layout.load,Layout.join,copies.code,mark,rear,List.append_assoc] using hit

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Burst
