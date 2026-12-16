import Rule30.HiddenTileHollyApexExtraSource
import Rule30.ForwardLoomBobbinCompare

/-! The last finite exhaustion among these sixteen initial queues
is at pop 138. The other six queues have infinite certificates, so
a flag held after pop 140 is exact for every later command. -/
namespace Rule30.TagRelay.Apex.Bank.Extra
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Ivy.Fifo (line)
open ForwardLoom.Bobbin (source blank five)
open ForwardLoom.Bobbin.Fifo (scan turns halt)
open ForwardLoom.Bobbin.Fifo.Depth (Open survives drop)
set_option maxRecDepth 9000
set_option maxHeartbeats 50000000

/-- A specification for the tests only. No control code reads this list. -/
def stop (v : Nibble) : Nat := [45,0,50,138,0,0,55,75,0,133,0,70,128,65,60,0][v.val]!

private theorem witnessed (v : Nibble) : stop v≠0 →
    stop v≤138 ∧ atPop v (stop v-1)≠[] ∧ atPop v (stop v)=[] := by
  decide +revert +kernel

theorem allOnes (k : Nat) : atPop 15 (5*k)=input 15 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold atPop at *
    rw [five,ih];rfl

theorem infinite (v : Nibble) (z : stop v=0) (k : Nat) : atPop v k≠[] := by
  intro e
  by_cases a : v=15
  · subst v
    have h := blank _ k (4*k) e
    rw [show k+4*k=5*k by omega] at h
    exact List.cons_ne_nil _ _ ((allOnes k).symm.trans h)
  let s := turns (scan 0 (input v)) 3
  have l : s.write=4 ∧ s.ones≠[] ∧ s.ones.contains 3=false := by
    exact (by decide +kernel : ∀i : Nibble,stop i=0 → i≠15 →
      let b := turns (scan 0 (input i)) 3
      b.write=4 ∧ b.ones≠[] ∧ b.ones.contains 3=false) v z a
  have u : Open s.ones := by
    refine ⟨l.2.1,?_⟩
    intro i h r
    subst i
    have c : s.ones.contains 3=true := by simpa using h
    exact Bool.noConfusion (l.2.2.symm.trans c)
  obtain ⟨m,r⟩ := (drop (scan 0 (input v)) 3).mp ((halt _).mp ⟨k,e⟩)
  change (turns s m).ones=[] at r
  rw [show s=⟨4,s.ones⟩ from congrArg (fun q => ForwardLoom.Bobbin.Fifo.State.mk q s.ones) l.1] at r
  exact survives _ u _ r

theorem times (v : Nibble) (k : Nat) : atPop v k=[] ↔ stop v≠0 ∧ stop v≤k := by
  by_cases z : stop v=0
  · exact iff_of_false (infinite v z k) (by simp [z])
  obtain ⟨_,a,b⟩ := witnessed v z
  rw [and_iff_right z]
  have h := ForwardLoom.Bobbin.Logic.first (input v) a
    (by rw [Nat.sub_add_cancel (by omega)];exact b) k
  rwa [Nat.sub_add_cancel (by omega)] at h

theorem quiet (k : Nat) (l : 19≤k) : rules k=(idle,idle) := by
  change 18<k at l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm]
  rfl

theorem held (v : Nibble) (k : Nat) (l : 19≤k) : label v k=label v 19 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ,label,update,quiet (19+k) (by omega),ih]
    exact (by decide +kernel : ∀i : Nibble,replace idle (replace idle i)=i) _

theorem empty (v : Nibble) (k : Nat) : label v k=0 ↔ atPop v (date k)=[] := by
  by_cases l : k≤19
  · exact done v k l
  rw [held v k (by omega),done v 19 (by decide),times,times]
  have h := witnessed v
  unfold date
  omega

end Rule30.TagRelay.Apex.Bank.Extra
