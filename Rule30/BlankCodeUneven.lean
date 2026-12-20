import Rule30.BlankCodeCopies

/-!
Undo one step even when consecutive occurrences have different
gaps. Blank letters and both letters at every cut have determined
preimages. Thus every previous copy occupies the same relative
interval as the original one.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {s : Row} {c i : Int} {h u v : Nat}
open Center
open Center.Reverse (word short)

variable {S : Int → Prop} {r l : Int}

theorem Copies.pull (q : Copies m (step x) b S) (p : 8≤m) (a : Mark (step x) b)
    (safe : Ends (step x) → Ends x) :
    Copies m x (b+1) S ∧ PairOff x (b+↑m) := by
  have endAt (i : Int) (v : S i) : PairOff x (b+i+↑m) := by
    rw [Int.add_assoc]
    exact q.zeros p a safe (q.stop v)
  have z : PairOff x (b+↑m) := by simpa using endAt _ q.first
  refine ⟨⟨q.first,q.separate,?_,?_⟩,z⟩
  · intro i h
    rw [show b+1+i=b+i+1 by omega]
    exact (q.matchAt i h).lift z (endAt i h)
  intro r l
  apply Classical.byContradiction
  intro no
  have cut : Cut m S r := by
    intro i g d
    apply Classical.byContradiction
    intro e
    exact no ⟨i,g,by omega,by omega⟩
  have g := q.zeros p a safe (cut.next (by intro v;exact no ⟨r,v,by omega,by omega⟩))
  rw [show b+1+r=b+(r+1) by omega,g.2] at l
  contradiction

theorem Copies.spread (e : Edge x b) (z : Steady x) (p : 8≤m)
    (q : Copies m (run x t) (b-↑t) S) :
    ∃d : Int, 2*((t:Int)-7)≤d ∧ Last m (fromEdge (run x t) (b-↑t)) d := by
  induction t with
  | zero =>
    have used : Used m (fromEdge (run x 0) (b-↑(0:Nat))) :=
      ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (e.after _).1⟩
    obtain ⟨d,v⟩ := used.last
    exact ⟨d,by have := v.lo;omega,v⟩
  | succ t ih =>
    by_cases h : t+1<8
    · have u : Used m (fromEdge (run x (t+1)) (b-↑(t+1))) :=
        ⟨0,by omega,by omega,by rw [fromEdge,Int.add_zero];exact (e.after _).1⟩
      obtain ⟨d,v⟩ := u.last
      exact ⟨d,by have := v.lo;omega,v⟩
    have mark := old_edge (t:=t+1) e (by omega)
    rw [run] at q mark
    obtain ⟨w,v⟩ := q.pull p mark (z t)
    rw [show b-↑(t+1)+1=b-↑t by omega] at w
    obtain ⟨d,g,a⟩ := ih w
    rw [show b-↑t=b-↑(t+1)+1 by omega] at a
    exact ⟨d+2,by omega,advance a v⟩

end Rule30.BlankCode
