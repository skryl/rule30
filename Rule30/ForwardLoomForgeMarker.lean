import Rule30.ForwardLoomForge

/-! Spatial 11011110011 at a stationary port identifies exactly
the live 11 command or a delayed report on the second digit. -/
namespace Rule30.ForwardLoom.Forge

def alarm : Detector :=
  ⟨-10,[true,true,false,true,true,true,true,false,false,true,true],by decide⟩
def atPort (x : Row) (p : Int) : Row := fun i => x (port p+i)
def slice (v : Nat) (i : Nat) := (v >>> i)%2^11
def signal (u v : Block) (t : Nat) := slice (pair u v t) ((506-t)%272)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem unique : ∀t : Fin 272,∀u v,signal u v t.val=1659 ↔ (t.val=9 ∧ u=3) ∨ (t.val=67 ∧ u=6) := by
  decide +kernel

theorem mask (v i : Nat) :
    slice v i=1659 ↔ ∀j : Fin 11,v.testBit (i+j.val)=alarm.pattern.get j := by
  have a : ∀j : Fin 11,(1659:Nat).testBit j.val=alarm.pattern.get j := by decide
  have b (k : Nat) : (slice v i).testBit k=if k<11 then v.testBit (i+k) else false := by
    rw [slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    split <;> rename_i e <;> simp [e]
  constructor
  · intro e j
    have h := b j.val
    rw [e,if_pos j.isLt] at h
    exact h.symm.trans (a j)
  intro h
  apply Nat.eq_of_testBit_eq
  intro k
  rw [b]
  split
  · rename_i e;exact (h ⟨k,e⟩).trans (a ⟨k,e⟩).symm
  exact (Nat.testBit_lt_two_pow (show 1659<2^k from
    Nat.lt_of_lt_of_le (show 1659<2^11 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable (s : Line) (t : Nat) (p : Int)

theorem aligned (i : Int) :
    (alarm.fires (fun j => run (row s) t (i+10+j))) ↔
      slice (pair (s (-((i+244-↑t)/272))) (s (-((i+244-↑t)/272+1))) t)
        ((i+244-↑t)%272).toNat=1659 := by
  rw [mask,Detector.fires]
  change (∀j : Fin 11,run (row s) t (i+10+(-10+↑j.val))=alarm.pattern.get j) ↔ _
  apply forall_congr'
  intro j
  rw [orbit,now,show i+10+(-10+↑j.val)+244-↑t=i+244-↑t+↑j.val by omega,
    window s t _ _ (by omega)]

theorem mark :
    alarm.fires (atPort (run (row s) t) p) ↔
      (t%272=9 ∧ s (-((port p-10+244-↑t)/272))=3) ∨
      (t%272=67 ∧ s (-((port p-10+244-↑t)/272))=6) := by
  have h := aligned s t (port p-10)
  rw [show port p-10+10=port p by omega,
    show ((port p-10+244-↑t)%272).toNat=(506-t%272)%272 by unfold port;omega] at h
  have e (u v : Block) : pair u v t=pair u v (t%272) := by
    unfold pair clock
    rw [show t%272%17=t%17 by omega]
  rw [e] at h
  exact h.trans (unique ⟨t%272,by omega⟩ _ _)

def Rings (v : Block) (u : Nat) := (u=9 ∧ v=3) ∨ (u=67 ∧ v=6)

theorem reports :
    alarm.fires (atPort (run (row s) t) p) ↔
      ∃k : Nat,∃u,t=period*k+u ∧ Rings (s (↑k-p)) u := by
  rw [mark]
  unfold period port Rings
  constructor
  · rintro (⟨h,v⟩|⟨h,v⟩)
    · exact ⟨t/272,9,by omega,.inl ⟨rfl,by rwa
        [show ↑(t/272:Nat)-p= -((272*p-10+244-↑t)/272) by omega]⟩⟩
    exact ⟨t/272,67,by omega,.inr ⟨rfl,by rwa
      [show ↑(t/272:Nat)-p= -((272*p-10+244-↑t)/272) by omega]⟩⟩
  rintro ⟨k,u,rfl,⟨rfl,v⟩|⟨rfl,v⟩⟩
  · left
    exact ⟨by omega,by rwa [show -((272*p-10+244-↑(272*k+9:Nat))/272)=↑k-p by omega]⟩
  right
  exact ⟨by omega,by rwa [show -((272*p-10+244-↑(272*k+67:Nat))/272)=↑k-p by omega]⟩

end Rule30.ForwardLoom.Forge
