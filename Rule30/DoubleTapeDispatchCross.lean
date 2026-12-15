import Rule30.DoubleTapeDispatchReturn

/-! On the B branch a one-cell edit to A's control leaves B's
next write and carry unchanged, but changes every subsequent B
write and carry after rearming. Such openings recur indefinitely. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
set_option Elab.async false

def switchA (y : Row) (j : Int) := Direction.Cascade.force y (j+247) (!enableA y j)

def Crossed (y : Row) (j : Int) :=
  let z := switchA y j
  z (j+247)≠y (j+247) ∧ (∀ i≠j+247, z i=y i) ∧
  first y j=false ∧ second y j=true ∧
  first (frame y 8) (j-16)=false ∧ first (frame z 8) (j-16)=true ∧
  second (frame y 8) (j-16)=false ∧ second (frame z 8) (j-16)=false ∧
  carryB y j=true ∧ carryB z j=true ∧
  ∀ t,
    let a := edge (j-128) t
    let u := frame y (64+8*t)
    let v := frame z (64+8*t)
    Live u a true (cycle true t) ∧ Live v a true (cycle false t) ∧
    second u a≠second v a ∧ carryB u a≠carryB v a

variable {y : Row} {j : Int} {q p : Bool}

theorem Live.pulse (h : Live y j q p) : switchA y j=set y j q q := by
  have s := h.dual.1
  have u := s.2.2.1
  have v := s.2.2.2.1
  have same : y (j+262)=(!q) := by
    rw [enableB] at v
    exact (Bool.not_not _).symm.trans (congrArg Bool.not v)
  funext i
  rw [switchA,u,Bool.not_not,set]
  by_cases hi : i=j+262
  · subst i
    rw [Direction.Cascade.force,if_neg (by omega),Direction.Cascade.force,if_pos rfl,same]
  exact (if_neg hi).symm

theorem Live.reset (h : Live y j q p) :
    Live (frame (switchA y j) 64) (j-128) q false := by
  rw [h.pulse]
  have s := h.return q q
  rw [state,Bool.xor_self,Bool.false_and] at s
  exact s

theorem cycle.opposite (t : Nat) : cycle true t≠cycle false t := by
  induction t with
  | zero => decide
  | succ t ih => exact (show ∀ a b : Bool, a≠b → (!a)≠(!b) by decide) _ _ ih

theorem Live.cross (h : Live y j true true) : Crossed y j := by
  let z := switchA y j
  have a : Written y j false true false true := h.dual.1
  have b : Written z j false true true true := by
    unfold z
    rw [h.pulse]
    exact h.dual.2 true true
  obtain ⟨x,y',_,_,i,k,_,m⟩ := a
  obtain ⟨_,_,_,_,u,v,_,w⟩ := b
  refine ⟨?_,fun _ ne => if_neg ne,x,y',i,u,k,v,m,w,?_⟩
  · rw [switchA,Direction.Cascade.force,if_pos rfl,enableA]
    simp
  intro t
  have next : Live (frame y 64) (j-128) true true := by
    have n := h.run 8
    rw [show edge j 8=j-128 by unfold edge;omega] at n
    exact n
  have r := next.run t
  have s := h.reset.run t
  rw [←Ruler.add] at r s
  refine ⟨r,s,?_,?_⟩
  · exact (r.dual.1.2.1.symm ▸ s.dual.1.2.1.symm ▸ cycle.opposite t)
  have r' := r.dual.1.2.2.2.2.2.2.2
  have s' := s.dual.1.2.2.2.2.2.2.2
  rw [r',s',rightBit,rightBit,Bool.true_and,Bool.true_and,Bool.and_true,Bool.and_true]
  exact cycle.opposite t

theorem Live.recur (h : Live y j true p) (t : Nat) :
    Crossed (frame y (8*t)) (edge j t) ∨
    Crossed (frame y (8*(t+1))) (edge j (t+1)) := by
  cases val : cycle p t with
  | true => exact Or.inl (Live.cross (val ▸ h.run t))
  | false =>
    have a := h.run (t+1)
    rw [cycle,val] at a
    exact Or.inr a.cross

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
