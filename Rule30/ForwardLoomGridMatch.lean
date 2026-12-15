import Rule30.ForwardLoomGridScale

/-! Three binary scales. Equal lower scales drain. Processing the
two lower contributions separately leaves a live UV cycle in either
order. The signed templates are checked by reduction on constants. -/
namespace Rule30.ForwardLoom.Grid
open Runs

theorem addPower (a b : Nat) : (2:Int)^(a+b)=2^a*2^b := by
  induction b with
  | zero => rw [Int.pow_zero,Int.mul_one];rfl
  | succ b ih => rw [← Nat.add_assoc,Int.pow_succ,ih,Int.pow_succ _ b,Int.mul_assoc]

def large : Runs := ⟨0,1,1,2,1,1,1⟩
def left : Runs := ⟨0,-1,0,0,0,2,1⟩
def right : Runs := ⟨0,1,-2,2,1,-2,0⟩
def pair := left.layer right 1
def field (i j k : Nat) : Runs :=
  ((empty.layer left (2^i)).layer right (2^j)).layer large (2^k)

theorem baseDrain : large.drains (-8) := by
  have g : (large.jump 2).drains 0 := by
    refine ⟨by decide,?_,?_⟩
    · rfl
    intro i h
    exact False.elim (Nat.not_lt_zero _ h)
  exact (journey large 2).clock (by unfold ok;simp [large]) _ g

theorem together (i k : Nat) (l : i+3≤k) :
    Chain (field i i k) large (-4) := by
  let q := k-i
  have b : 3≤q := by unfold q;omega
  have e : field i i k=empty.layer (pair.layer large (2^q)) (2^i) := by
    rw [overlay,←addPower,show i+q=k by unfold q;omega,pair,overlay,Int.mul_one];rfl
  have d := descend pair large q
  rw [Runs.clear pair b (by decide),Runs.skip pair b (by decide) (by decide)] at d
  rw [e]
  exact (plain _ rfl i).thenStep d

theorem drain {i k : Nat} (l : i+3≤k) (h : (field i i k).ok) :
    (field i i k).drains (-12) :=
  (together i k l).clock h _ baseDrain

def last (x y : Runs) := (((x.jump 3).layer y 1).jump 3).layer large 1

def checked (x y : Runs) :=
  x.p=0 ∧ (x.jump 3).down=x.jump 3 ∧
  (((x.jump 3).layer y 1).jump 3).down=((x.jump 3).layer y 1).jump 3 ∧
  ((last x y).jump 2).down=(last x y).jump 2 ∧ 0<((last x y).jump 2).sum

theorem apart (x y : Runs) (a : checked x y) (i j k : Nat)
    (u : i+3≤j) (v : j+3≤k)
    (h : (((empty.layer x (2^i)).layer y (2^j)).layer large (2^k)).ok) :
    (((empty.layer x (2^i)).layer y (2^j)).layer large (2^k)).live := by
  obtain ⟨p,b,c,f,g⟩ := a
  let r := j-i
  let s := k-j
  have m : 3≤r := by unfold r;omega
  have n : 3≤s := by unfold s;omega
  have e : ((empty.layer x (2^i)).layer y (2^j)).layer large (2^k)=
      empty.layer (x.layer (y.layer large (2^s)) (2^r)) (2^i) := by
    rw [overlay,←addPower,show i+r=j by unfold r;omega,overlay,←addPower,
      show j+s=k by unfold s;omega]
  rw [e] at h ⊢
  have a := plain (x.layer (y.layer large (2^s)) (2^r)) p i
  have d := descend x (y.layer large (2^s)) r
  rw [Runs.clear x m b,overlay (x.jump 3),Int.one_mul] at d
  have q := descend ((x.jump 3).layer y 1) large s
  rw [Runs.clear _ n c] at q
  have z := ((a.thenStep d).thenStep q).thenStep (journey (last x y) 2)
  exact z.back h (stable (z.valid h) g f)

theorem unequal {i j k : Nat} (u : i+3≤j ∨ j+3≤i)
    (v : i+3≤k) (w : j+3≤k) (h : (field i j k).ok) : (field i j k).live := by
  rcases u with a|a
  · exact apart left right (by unfold checked;decide) i j k a w h
  unfold field at h ⊢
  rw [exchange empty left right] at h ⊢
  exact apart right left (by unfold checked;decide) j i k a v h

end Rule30.ForwardLoom.Grid
