import Rule30.BobbinLogicSplit
import Rule30.ForwardLoomBobbinPop

/-! A partial sweep of the actual five-rule queue can only discard
a prefix and append at the end. The comparison also permits any
process with these same two length bounds and retention property. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Block
open HiddenTile.Ivy.Fifo (Word line tick)
open Action (rep)
set_option Elab.async false

def piece (w : Tape) (i n : Nat) := (w.drop i).take n

/-- k counts high pops, not the raw zero commands between them. -/
structure Shift (u v : Tape) (k : Nat) : Prop where
  short : u.length≤v.length+k
  long : v.length≤u.length+k
  keeps : ∀i n,k+i+n≤u.length → piece v i n=piece u (k+i) n

variable {u v w : Tape} {k l : Nat}

theorem Shift.refl (u : Tape) : Shift u u 0 :=
  ⟨Nat.le_refl _,Nat.le_refl _,fun i _ _ => by rw [Nat.zero_add i]⟩

theorem Shift.trans (a : Shift u v k) (b : Shift v w l) : Shift u w (k+l) := by
  have := a.short
  refine ⟨by have := b.short;omega,by have := a.long;have := b.long;omega,?_⟩
  intro i n bound
  rw [b.keeps i n (by omega),a.keeps _ _ (by omega),Nat.add_assoc]

theorem Shift.pop (s : State) (live : s.ones≠[]) : Shift s.ones (Fifo.pop s).ones 1 := by
  obtain ⟨q,_|⟨r,t⟩⟩ := s
  · contradiction
  have bound := (by decide : ∀q r : Digit,(put q r).length≤2) q r
  change Shift (r::t) (t++put q r) 1
  constructor
  · rw [List.length_cons,List.length_append];omega
  · rw [List.length_cons,List.length_append];omega
  intro i n h
  rw [List.length_cons] at h
  rw [piece,List.take_drop,List.take_append_of_le_length (by omega),←List.take_drop,
    Nat.add_comm 1 i,piece,List.drop_succ_cons]

/-- All raw command cuts are covered, even after the tape has emptied. -/
theorem step (w : Word) (t : Nat) :
    ∃k,k≤1 ∧ Shift (read w t).ones (read w (t+1)).ones k := by
  cases h : line source w t with
  | nil =>
    refine ⟨0,by decide,?_⟩
    rw [read,read,tick,h]
    exact Shift.refl []
  | cons b xs =>
    cases b
    · refine ⟨0,by decide,?_⟩
      rw [read,read,tick,h,phase.add]
      exact Shift.refl _
    have e := advance (t:=t) (m:=0) (w:=w) (v:=xs) h
    rw [e.2.2]
    exact ⟨1,by decide,Shift.pop _ (by rw [e.1];simp)⟩

theorem commands (w : Word) (t m : Nat) :
    ∃k,k≤m ∧ Shift (read w t).ones (read w (t+m)).ones k := by
  induction m with
  | zero => exact ⟨0,by decide,Shift.refl _⟩
  | succ m ih =>
    obtain ⟨k,h,a⟩ := ih
    obtain ⟨l,r,b⟩ := step w (t+m)
    exact ⟨k+l,by omega,a.trans b⟩

theorem span (p : Tape) (m : Nat) : (rep p m).length=m*p.length := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

private theorem repeatAt (a p b : Tape) (m i : Nat) (l : i+p.length≤m*p.length) :
    piece (a++rep p (m+1)++b) (a.length+i) p.length =
    piece (a++rep p (m+1)++b) (a.length+i+p.length) p.length := by
  have e (z : Tape) : piece (rep p m++z) i p.length=piece (rep p m) i p.length := by
    rw [piece,List.take_drop,List.take_append_of_le_length (by rw [span];exact l),
      ←List.take_drop,piece]
  rw [List.append_assoc,piece,List.drop_append,Nat.add_assoc,piece,List.drop_append]
  change piece (rep p (m+1)++b) i _=piece (rep p (m+1)++b) (i+p.length) _
  conv => lhs;rw [rep.back,List.append_assoc,e]
  conv => rhs;rw [rep,List.append_assoc,piece,Nat.add_comm i p.length,List.drop_append]
  exact (e b).symm

/-- An X repeated m+1 times followed by a distinct equal-size Y
cannot move even one whole record earlier inside a new run of
repeated records. The new record and both flanks are arbitrary. -/
theorem alignment (a x y b c z d : Tape) (m k : Nat)
    (diff : x≠y) (same : x.length=y.length) (rate : x.length=z.length)
    (room : k+c.length≤m)
    (hit : Shift (a++rep x (m+1)++y++b) (c++rep z (m+1)++d) k) :
    k+c.length<a.length+x.length := by
  have live : 0<x.length := by
    apply Nat.pos_of_ne_zero
    intro h
    exact diff ((List.eq_nil_of_length_eq_zero h).trans
      (List.eq_nil_of_length_eq_zero (same.symm.trans h)).symm)
  let r := a++rep x m
  have s : r.length=a.length+m*x.length := by rw [show r=a++rep x m from rfl,
    List.length_append,span]
  have t := Nat.le_mul_of_pos_right m live
  obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (show k+c.length≤r.length by omega)
  apply Nat.lt_of_not_ge
  intro far
  have u := repeatAt c z d m i (by rw [←rate];omega)
  rw [←rate] at u
  rw [rep.back,←List.append_assoc] at hit
  change Shift (r++x++y++b) _ k at hit
  rw [hit.keeps _ _ (by simp only [List.length_append];omega),
    hit.keeps _ _ (by simp only [List.length_append];omega),
    show k+(c.length+i)=r.length by omega,
    show k+(c.length+i+x.length)=r.length+x.length by omega] at u
  simp only [piece,List.append_assoc,List.drop_left,List.take_left,List.drop_append,
    List.take_left' same.symm] at u
  exact diff u

end Rule30.ForwardLoom.Bobbin.Fifo.Block
