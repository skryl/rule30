import Rule30.BobbinLogicMarker

/-! On reusing one format a surplus of pops induces a period on
the still common part of the two physical words. An ordinary
Weave letter and the first eight generated bits break that period. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
open Action (rep)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open Burst (mark equal)
set_option Elab.async false

private theorem rotate (x y : Tape) (h : x++y=y++x) (k : Nat) :
    x++rep y k=rep y k++x := by
  induction k with
  | zero => simp [rep]
  | succ k ih =>
    rw [rep,←List.append_assoc,h,List.append_assoc,ih,List.append_assoc]

private theorem prefixOf {x v a b : Tape} (h : x++a=v++b)
    (l : x.length≤v.length) : v.take x.length=x := by
  have f := congrArg (List.take x.length) h
  rwa [List.take_left,List.take_append_of_le_length l,eq_comm] at f

theorem disjoint (x y : Tape) (ne : x++y≠y++x) (n : Nat) :
    x++rep y (n+1)≠rep y (n+1)++x := by
  intro e
  have pos : 0<y.length := by
    apply Nat.pos_of_ne_zero
    intro h
    exact ne (by simp [List.eq_nil_of_length_eq_zero h])
  let k := (n+1)*(x.length+1)
  have r : x++rep y k=rep y k++x := by
    rw [show k=_ from rfl,rep.mul,rotate _ _ e]
  have z : y++rep y k=rep y k++y := rotate _ _ rfl k
  have big : x.length+y.length≤(rep y k).length := by
    rw [span]
    have g := Nat.le_mul_of_pos_left (x.length+1) (Nat.succ_pos n)
    have b := Nat.mul_le_mul_right y.length g
    rw [Nat.succ_mul] at b
    have := Nat.le_mul_of_pos_right x.length pos
    apply Nat.le_trans _ b
    omega
  have a : (x++y)++rep y k=rep y k++(x++y) := by
    rw [List.append_assoc,z,←List.append_assoc,r,List.append_assoc]
  have b : (y++x)++rep y k=rep y k++(y++x) := by
    rw [List.append_assoc,r,←List.append_assoc,z,List.append_assoc]
  have s := prefixOf a (by rw [List.length_append];omega)
  have t := prefixOf b (by rw [List.length_append];omega)
  rw [List.length_append] at s t
  rw [Nat.add_comm] at t
  exact ne (s.symm.trans t)

theorem different (c : Layout) (h : c.distinct) (b d : Bool) :
    mark c b≠c.code (Shape.bit d) := by
  let u := c.cell true
  let v := c.cell false
  have claim (r n : Nat) :
      u++rep v (r+1)++rep v n≠rep v (r+1)++u++rep v n :=
    fun e => disjoint u v h r (List.append_cancel_right e)
  have front (r n : Nat) :
      v++(u++rep v (r+1)++rep v n)≠v++(rep v (r+1)++u++rep v n) :=
    fun e => claim r n (List.append_cancel_left e)
  cases b <;> cases d
  · simpa [u,v,rep,Burst.mark,Weave.letter,Layout.code,Shape.bit] using claim 1 5
  · simpa [u,v,rep,Burst.mark,Weave.letter,Layout.code,Shape.bit] using claim 2 4
  · simpa [u,v,rep,Burst.mark,Weave.letter,Layout.code,Shape.bit] using front 0 5
  · simpa [u,v,rep,Burst.mark,Weave.letter,Layout.code,Shape.bit] using front 1 4

private theorem inside (a b c : Tape) (i r : Nat) (l : i+r≤b.length) :
    piece (a++b++c) (a.length+i) r=piece b i r := by
  rw [piece,List.append_assoc,List.drop_append,List.take_drop,
    List.take_append_of_le_length l,←List.take_drop,piece]

/-- The common middle has d records followed by a differing
equal-sized marker. An excess of d individual pops is impossible. -/
theorem overlap (a b u z x y : Tape) (k d : Nat)
    (pos : 0<d) (len : u.length=d*z.length) (ne : u.take z.length≠z)
    (align : k+b.length=a.length+d)
    (hit : Shift (a++(u++z)++x) (b++(u++z)++y) k) : False := by
  have h (i : Nat) (r : i≤z.length) :
      piece (u++z) (i*d) z.length=piece (u++z) 0 z.length := by
    induction i with
    | zero => rw [Nat.zero_mul]
    | succ i ih =>
      have g : (i+1)*d≤u.length := by rw [len,Nat.mul_comm d];exact Nat.mul_le_mul_right d r
      rw [Nat.succ_mul] at g
      have f := hit.keeps (b.length+i*d) z.length
        (by simp only [List.length_append];omega)
      rw [show k+(b.length+i*d)=a.length+(i*d+d) by omega,inside _ _ _
        _ _ (by rw [List.length_append];omega),inside _ _ _ _ _ (by rw [List.length_append];omega)] at f
      rw [Nat.succ_mul,←f,ih (by omega)]
  have g := h z.length (Nat.le_refl _)
  rw [Nat.mul_comm,←len,piece,List.drop_left,List.take_length,piece,List.drop_zero] at g
  rw [List.take_append_of_le_length (by rw [len];exact Nat.le_mul_of_pos_left _ pos)] at g
  exact ne g.symm

end Rule30.ForwardLoom.Bobbin.Fifo.Block.Stream
