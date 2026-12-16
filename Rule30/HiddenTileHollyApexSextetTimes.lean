import Rule30.HiddenTileHollyApexSocketRun
import Rule30.ForwardLoomBobbinCompare

/-! Six independent X/Y choices with one trailing zero.
The 23 finite exhaustions have witnessed first times. Of the other
41, each reaches the permanent open set or a short cycle. -/
namespace Rule30.TagRelay.Apex.Bank.Sextet
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (scan turns halt State)
open ForwardLoom.Bobbin.Fifo.Depth (Open survives drop)
set_option maxRecDepth 12000
set_option maxHeartbeats 90000000

abbrev Six := Fin 64
def bits (v : Six) := [v.val.testBit 0,v.val.testBit 1,v.val.testBit 2,
  v.val.testBit 3,v.val.testBit 4,v.val.testBit 5]
def input (v : Six) := ForwardLoom.Bobbin.Fifo.load (bits v)
def atPop (v : Six) := line source (input v)
def stop (v : Six) := [67,0,72,0,0,87,77,0,82,118,0,0,0,97,82,0,
  77,0,87,0,108,118,0,0,0,0,0,0,0,0,87,117,0,0,82,0,113,0,92,0,0,0,113,0,
  0,0,0,112,0,0,0,0,0,0,0,107,0,0,0,102,0,97,92,0][v.val]!

def horizon (v : Six) := [0,2,0,2,13,0,0,2,0,0,13,3,9,0,0,16,
  0,2,0,2,0,0,13,3,2,2,9,10,2,14,0,0,2,2,0,2,0,3,0,16,2,2,0,3,
  2,9,13,0,2,2,3,16,2,3,9,0,2,15,3,0,15,0,0,0][v.val]!

private theorem witnessed (v : Six) : stop v≠0 →
    atPop v (stop v-1)≠[] ∧ atPop v (stop v)=[] := by decide +revert +kernel

private theorem cycle (s : State) (e : turns s 2=s)
    (a : s.ones≠[]) (b : (turns s 1).ones≠[]) (m : Nat) :
    (turns s m).ones≠[] ∧ (turns s (m+1)).ones≠[] := by
  induction m with
  | zero => exact ⟨a,b⟩
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    rw [show m+1+1=2+m by omega,turns.add,e]
    exact ih.1

theorem infinite (v : Six) (z : stop v=0) (k : Nat) : atPop v k≠[] := by
  intro e
  let s := turns (scan 0 (input v)) (horizon v)
  have h : s.ones≠[] ∧
      (s.write=4 ∧ s.ones.contains 3=false ∨ turns s 2=s ∧ (turns s 1).ones≠[]) := by
    exact (by decide +kernel : ∀i : Six,stop i=0 →
      let u := turns (scan 0 (input i)) (horizon i)
      u.ones≠[] ∧ (u.write=4 ∧ u.ones.contains 3=false ∨
        turns u 2=u ∧ (turns u 1).ones≠[])) v z
  obtain ⟨m,r⟩ := (drop (scan 0 (input v)) (horizon v)).mp ((halt _).mp ⟨k,e⟩)
  change (turns s m).ones=[] at r
  rcases h.2 with l|l
  · have u : Open s.ones := by
      refine ⟨h.1,?_⟩
      intro i g p
      subst i
      have c : s.ones.contains 3=true := by simpa using g
      exact Bool.noConfusion (l.2.symm.trans c)
    rw [show s=⟨4,s.ones⟩ from congrArg (fun q => State.mk q s.ones) l.1] at r
    exact survives _ u _ r
  exact (cycle _ l.1 h.1 l.2 m).1 r

theorem times (v : Six) (k : Nat) : atPop v k=[] ↔ stop v≠0 ∧ stop v≤k := by
  by_cases z : stop v=0
  · exact iff_of_false (infinite v z k) (by simp [z])
  obtain ⟨a,b⟩ := witnessed v z
  rw [and_iff_right z]
  have h := ForwardLoom.Bobbin.Logic.first (input v) a
    (by rw [Nat.sub_add_cancel (by omega)];exact b) k
  rwa [Nat.sub_add_cancel (by omega)] at h

end Rule30.TagRelay.Apex.Bank.Sextet
