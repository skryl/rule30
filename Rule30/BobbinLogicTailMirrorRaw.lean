import Rule30.BobbinLogicTailMirrorSource
import Rule30.ForwardLoomBobbinSuffixRaw

/-! The three outcomes are intrinsic to the binary five-appendant
queue. A smaller operand produces an eventual command cycle. A larger
one produces unbounded binary length. Only equality exhausts. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
open HiddenTile.Ivy.Fifo (Word line table tick)
set_option Elab.async false

def Cycles (w : Word) :=
  ∃i j,i<j ∧ ∀n,phase (i+n)=phase (j+n) ∧
    line source w (i+n)=line source w (j+n)

def Bounded (w : Word) := ∃b,∀t,(line source w t).length≤b

variable {w x y : Word} {i j : Nat}

theorem repeatFrom (l : i<j) (p : phase i=phase j)
    (e : line source w i=line source w j) : Cycles w := by
  refine ⟨i,j,l,fun n => ?_⟩
  induction n with
  | zero => exact ⟨p,e⟩
  | succ n ih =>
    have t : table source (i+n)=table source (j+n) := congrArg birth ih.1
    rw [Nat.add_succ,Nat.add_succ,phase.add,phase.add,tick,tick,ih.1,ih.2,t]
    exact ⟨rfl,rfl⟩

theorem nextPhase (w : Word) (i : Nat) :
    phase (stamp w (i+1))=(read w (stamp w i)).write :=
  (scan.write _ _).symm

theorem cycleOf (l : i<j) (e : read w (stamp w i)=read w (stamp w j))
    (a : ∀k,line source w k≠[]) : Cycles w := by
  have g (k : Nat) : stamp w k<stamp w (k+1) := by
    have h : 0<(line source w (stamp w k)).length := Nat.pos_of_ne_zero (fun m => a _ (List.eq_nil_of_length_eq_zero m))
    rw [stamp]
    omega
  apply repeatFrom (i:=stamp w (i+1)) (j:=stamp w (j+1))
  · have s : ∀m n,m<n → stamp w m<stamp w n := by
      intro m n u
      induction u with
      | refl => exact g m
      | step z ih => exact Nat.lt_trans ih (g _)
    exact s _ _ (by omega)
  · rw [nextPhase,nextPhase,e]
  rw [stamp,stamp,produced,produced,e]

theorem cycles (l : order x y=.lt) : Cycles (input x y) := by
  have e := (smaller l).2.1
  have g : ∀k,line source (input x y) k≠[] := by
    intro k a
    have u := (sameOrder x y).mpr ((equality x y).mp ⟨k,a⟩)
    rw [l] at u
    contradiction
  apply cycleOf (i:=time x y) (j:=time x y+2) (by omega) _ g
  rw [Fifo.exact,Fifo.exact,turns.add,←Fifo.exact]
  exact e.symm

theorem unbounded (l : order x y=.gt) : ¬Bounded (input x y) := by
  rintro ⟨b,e⟩
  let w := input x y
  let i := time x y
  let s := read w (stamp w i)
  have a : 0<rate s.ones := (greater l).2.1
  have v : (turns s (3*(b+1))).ones.length=s.ones.length+(b+1)*rate s.ones :=
    (greater l).2.2 (b+1)
  have g : (read w (stamp w (i+3*(b+1)))).ones.length≤b :=
    Nat.le_trans (Suffix.boundScan _ _) (e _)
  rw [Fifo.exact,turns.add,←Fifo.exact] at g
  change (turns s (3*(b+1))).ones.length≤b at g
  have m := Nat.mul_le_mul_left (b+1) a
  rw [v] at g
  omega

theorem bounded (h : Cycles w) : Bounded w := by
  obtain ⟨i,j,l,g⟩ := h
  have init (q : Nat) : ∃b,∀n,n≤q → (line source w n).length≤b := by
    induction q with
    | zero => exact ⟨(line source w 0).length,fun n z => by rw [show n=0 by omega];omega⟩
    | succ q ih =>
      obtain ⟨b,e⟩ := ih
      refine ⟨b+(line source w (q+1)).length,fun n z => ?_⟩
      by_cases k : n=q+1
      · rw [k];omega
      exact Nat.le_trans (e n (by omega)) (by omega)
  obtain ⟨b,e⟩ := init j
  refine ⟨b,fun n => ?_⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases k : n≤j
    · exact e n k
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show j≤n by omega)
    rw [←(g r).2]
    exact ih _ (by omega)

theorem growsWithoutCycle (l : order x y=.gt) : ¬Cycles (input x y) :=
  fun h => unbounded l (bounded h)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror
