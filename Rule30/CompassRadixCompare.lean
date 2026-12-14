import Rule30.CompassRadixChoice

/-!
Both program branches return to the same comparison at X+2. The
peer bit controls whether this step changes X or the low digit D.
The two branch orbits never share a rank.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Radix
open Gray (Words index)
open Ruler (frame)

def registersUp (n : Nat) : Words := ⟨value 3 (n >>> 3),digit 2 n⟩

theorem forward (p : Program) (x : Nat) {m d : Nat} (u : m≤2) (a : d≤m) :
    registersUp (rank 2 (m::p) ((m+1)*x+d))=⟨x,d⟩ := by
  have f : top 2 (m::p)=m := Nat.min_eq_left u
  have b := splitDigit (w:=2) (by decide) (m::p) (d:=d) (by rw [f];exact a) x
  rw [f,List.tail_cons] at b
  rw [b,registersUp,(decoded u a _).2,block,above u,recover (by decide)]

theorem compare (p : Program) (x : Nat) :
    registersUp (fork 0 p x)=⟨x,0⟩ ∧ registersUp (fork 1 p x)=⟨x,0⟩ ∧
      registersUp (rank 2 (0::p) (x+1))=⟨x+1,0⟩ ∧
      registersUp (rank 2 (1::p) (2*x+1))=⟨x,1⟩ := by
  have u (z : Nat) : registersUp (rank 2 (0::p) z)=⟨z,0⟩ := by
    simpa using forward p z (m:=0) (d:=0) (by decide) (by decide)
  exact ⟨by rw [fork,Nat.one_mul];exact u x,
    forward p x (m:=1) (d:=0) (by decide) (by decide),u _,forward p x (by decide) (by decide)⟩

theorem apart (p : Program) (x y : Nat) : rank 2 (0::p) x≠rank 2 (1::p) y :=
  separate (i:=0) (by decide) (by simp [setting,top];decide) _ _

theorem again (p : Program) (x : Nat) :
    (rank 3 p (x+2)).testBit 0=(rank 3 p x).testBit 0 := by
  rw [opposite (step (w:=3) (by decide) p (x+1)),opposite (step (by decide) p x),Bool.not_not]

theorem recurring {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) (r : Nat) :
    (rank 3 p (x+2*r)).testBit 0=false := by
  induction r with
  | zero => simpa using e
  | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,again,ih]

theorem literal {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) :
    0=index (fork 0 p x) ∧ 0=index (fork 1 p x) ∧
      (Gray.gray (fork 0 p x)).testBit 1=true ∧ (Gray.gray (fork 1 p x)).testBit 1=false := by
  obtain ⟨u,v⟩ := select e
  rw [u,v]
  refine ⟨down ?_,down ?_,?_,?_⟩
  · rw [Nat.testBit_zero];simp;omega
  · rw [Nat.testBit_zero];simp;omega
  all_goals
    rw [Gray.bit,Nat.testBit_add_one,Nat.testBit_add_one,Nat.testBit_add_one,
      Nat.testBit_zero,Nat.testBit_zero]
    rw [Bool.eq_iff_iff]
    simp
    omega

theorem paths {p : Program} {x : Nat} (e : (rank 3 p x).testBit 0=false) :
    3≤pointer 2 (0::p) x ∧ pointer 2 (1::p) (2*x)=0 := by
  obtain ⟨_,a,_,b⟩ := literal e
  have g : eligible 2 (fork 1 p x) 0 :=
    ⟨Sweep.zero a,by rw [withinBlock (by decide)];rfl,b⟩
  have h := (counter (w:=2) (by decide) (1::p) (2*x)).1
  constructor
  · have v := (boundary (w:=2) (by decide) (0::p) x 1).mpr
    apply v
    simp [modulus,top]
  by_cases u : 0<pointer 2 (1::p) (2*x)
  · exact False.elim (h.2 0 u g)
  omega

end Rule30.Rotor.Front.Pair.Compass.Radix
