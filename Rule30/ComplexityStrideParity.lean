import Rule30.ComplexityStrideScript

/-!
A finite sequence of conditional complements is executed by the same
moving pair. The initial register is independent of the control data.
The physical western tape is computed from the desired command stream.
-/

namespace Rule30.Complexity.Stride.Script
open Twin
set_option Elab.async false

def drive (d : Nat → Bool) : Stream := fun j =>
  ⟨true,phase j || d j,d j,rfl⟩

theorem prepared (d : Nat → Bool) (j : Nat) :
    Code (phase j) (drive d j).b (drive d j).c (drive d j).d := by
  unfold drive Code
  cases phase j <;> cases d j <;> simp

def data (d : Nat → Bool) (v : Bool) : Frame
  | 0 => true
  | 1 => v
  | i+2 => sheet (drive d) 0 i

def install (d : Nat → Bool) (v : Bool) (n : Nat) := seed (3*n+2) (data d v)

variable {x : Row} {u : Int} {n t : Nat} {d : Nat → Bool} {v : Bool}

theorem independent (a b : Nat → Bool) (v w : Bool) (n : Nat)
    (e : ∀j<n,a j=b j) (i : Int) (l : i ≠ -1) :
    install a v n i=install b w n i := by
  unfold install seed
  split
  · unfold extend
    split
    · generalize z : (-i).toNat = k at *
      match k with
      | 0 => rfl
      | 1 => omega
      | k+2 =>
        simp only [data,sheet]
        apply bounded
        intro j _ p
        unfold drive
        rw [e j (by omega)]
    · rfl
  · rfl

theorem execute (a : Pair x u false v)
    (h : First x (u-2) (sheet (drive d) 0) (3*n)) (l : t≤n) :
    Pair (run x (2*t)) (u-t) (phase t) (sum d v t) := by
  apply runPair a
  · intro j b
    obtain ⟨q,r,s⟩ := labels h (j:=j) (by omega)
    unfold Ready
    rw [show u-j-2=u-2-j by omega,show u-j-3=u-2-j-1 by omega,
      show u-j-4=u-2-j-2 by omega,q,r,s]
    exact prepared d j
  · intro j b
    rw [show u-j-4=u-2-j-2 by omega]
    exact (labels h (j:=j) (by omega)).2.2

theorem oneStart (d : Nat → Bool) (v : Bool) (l : t≤n) :
    Pair (run (install d v n) (2*t)) (0-t) (phase t) (sum d v t) := by
  have g := start (3*n+2) (data d v)
  apply execute (n:=n) _ _ l
  · constructor
    · have a := g 0
      rw [extend,if_pos (by omega)] at a
      exact a
    · have a := g 1
      rw [extend,if_pos (by omega)] at a
      exact a
  · intro i b
    rw [show (0:Int)-2-↑i=0-↑(i+2:Nat) by omega,install,g,extend,if_pos (by omega)]
    rfl

theorem raw (d : Nat → Bool) (v : Bool) (l : t≤n) :
    run (install d v n) (2*t) (0-t-(if phase t then 0 else 1))=sum d v t := by
  have g := oneStart d v l
  unfold Pair at g
  cases h : phase t <;> rw [h] at g
  · exact g.2
  · simpa using g.1

end Rule30.Complexity.Stride.Script
