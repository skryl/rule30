import Rule30.BobbinShuntEdit
import Rule30.BobbinShuntFacts

/-! A high packet traverses an unedited or edited sweep. Both register sites can be forced independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank stage tally)
open Counter (stock stockStep data inc value)
set_option Elab.async false


variable {w : Word} {i : Index} {l : Bank} {c d : Pair}

def ldest (i : Index) (l : Bank) (d : Pair) :=
  work l+low (i+1)+d.2.toNat
def hdest (i : Index) (l : Bank) (d : Pair) :=
  work l+high (i+1)+d.1.toNat+d.2.toNat-1

structure Placed (w : Word) (i : Index) (l : Bank) (c d : Pair) : Prop where
  lo : w[work l+loWriter i c]?=some true
  hi : w[work l+hiWriter i c]?=some true
  lpos : tally (phi i) (w.take (work l+loWriter i c))+child (kind i c false)=ldest i l d
  hpos : tally (phi i) (w.take (work l+hiWriter i c))+child (kind i c true)=hdest i l d

structure SetUp (w : Word) (i : Index) (l : Bank) (c d : Pair)  : Prop extends Placed w i l c d where
  b : w[work l+low i]?=some d.2
  a : w[work l+high i]?=some d.1

theorem unedited (i : Index) (l r : Bank) (c : Pair) :
    SetUp (page i (l++c::r)) i l c (data i c) := by
  obtain ⟨a,b,x,y,e,f⟩ := checked i c
  obtain ⟨u,p⟩ := point x l r
  obtain ⟨v,q⟩ := point y l r
  refine ⟨⟨u,v,?_,?_⟩,(point a l r).1,(point b l r).1⟩
  · rw [p,Nat.add_assoc,e,ldest,Nat.add_assoc]
  rw [q,hdest]
  omega

def force (w : Word) (i : Index) (l : Bank) (d : Pair) :=
  (w.set (work l+high i) d.1).set (work l+low i) d.2

theorem forceSize (w : Word) (i : Index) (l : Bank) (d : Pair) :
    (force w i l d).length=w.length := by simp only [force,List.length_set]

theorem commands (i : Index) (l : Bank) :
    phi i+phase (work l+low i)=3 ∧ phi i+phase (work l+high i)=3 := by
  have f (a b : Nat) : phase (a+b)=phase a+phase b := Fin.ext (Nat.add_mod _ _ _)
  have e : phase (work l)=0 := by
    apply Fin.ext
    change (32970*l.length)%5=0
    rw [Nat.mul_mod]
    simp
  rw [f,f (work l),e,Fin.zero_add,Fin.zero_add]
  exact (dates i).2.2.2

theorem forced (q : SetUp w i l c d) (e : Pair) : SetUp (force w i l e) i l c e := by
  obtain ⟨u,v,z,_⟩ := order i c
  obtain ⟨a,b⟩ := commands i l
  obtain ⟨s,_⟩ := List.getElem?_eq_some_iff.mp q.b
  obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp q.a
  have f := q.lpos
  have g := q.hpos
  have p := q.b
  have r : (w.set (work l+high i) e.1)[work l+low i]?=some d.2 := by
    rw [List.getElem?_set_ne (by omega),p]
  unfold force
  refine ⟨⟨?_,?_,?_,?_⟩,List.getElem?_set_self (by rw [List.length_set];exact s),?_⟩
  · rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),q.lo]
  · rw [List.getElem?_set_ne (by omega),List.getElem?_set_ne (by omega),q.hi]
  · have h := slide (k:=work l+loWriter i c) r a e.2 (by omega)
    rw [List.take_set_of_le (by omega : work l+loWriter i c≤work l+high i)] at h
    unfold ldest at f ⊢
    omega
  · have h := slide (k:=work l+hiWriter i c) r a e.2 (by omega)
    have j := slide (k:=work l+hiWriter i c) q.a b e.1 (by omega)
    have k := (dates (i+1)).1
    have n := (dates (i+1)).2.1
    unfold hdest at g ⊢
    omega
  rw [List.getElem?_set_ne (by omega),List.getElem?_set_self t]


end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Shunt
