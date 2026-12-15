import Rule30.ForwardLoomForgeResult

/-! A second fixed detector identifies the ordinary occupied slot. -/
namespace Rule30.ForwardLoom.Forge.Drive

def valid : Detector :=
  ⟨64,[true,true,true,false,true,false,true,false,true],by decide⟩
def field (v : Nat) (i : Nat) := (v >>> i)%2^9
def lamp (u v : Block) (t : Nat) := field (pair u v t) ((308-t)%272)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem unique : ∀t : Fin 272,∀u v,lamp u v t.val=343 ↔ t.val=67 ∧ u=1 := by
  decide +kernel

theorem mask (v i : Nat) :
    field v i=343 ↔ ∀j : Fin 9,v.testBit (i+j.val)=valid.pattern.get j := by
  have a : ∀j : Fin 9,(343:Nat).testBit j.val=valid.pattern.get j := by decide
  have b (k : Nat) : (field v i).testBit k=if k<9 then v.testBit (i+k) else false := by
    rw [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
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
  exact (Nat.testBit_lt_two_pow (show 343<2^k from
    Nat.lt_of_lt_of_le (show 343<2^9 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))).symm

variable (s : Line) (t : Nat) (p : Int)

theorem aligned (i : Int) :
    (valid.fires (fun j => run (row s) t (i-64+j))) ↔
      field (pair (s (-((i+244-↑t)/272))) (s (-((i+244-↑t)/272+1))) t)
        ((i+244-↑t)%272).toNat=343 := by
  rw [mask,Detector.fires]
  change (∀j : Fin 9,run (row s) t (i-64+(64+↑j.val))=valid.pattern.get j) ↔ _
  apply forall_congr'
  intro j
  rw [orbit,now,show i-64+(64+↑j.val)+244-↑t=i+244-↑t+↑j.val by omega,
    window s t _ _ (by omega)]

theorem occupied :
    valid.fires (atPort (run (row s) t) p) ↔
      t%272=67 ∧ s (-((port p+64+244-↑t)/272))=1 := by
  have h := aligned s t (port p+64)
  rw [show port p+64-64=port p by omega,
    show ((port p+64+244-↑t)%272).toNat=(308-t%272)%272 by unfold port;omega] at h
  have e (u v : Block) : pair u v t=pair u v (t%272) := by
    unfold pair clock
    rw [show t%272%17=t%17 by omega]
  rw [e] at h
  exact h.trans (unique ⟨t%272,by omega⟩ _ _)

theorem ordinary :
    valid.fires (atPort (run (row s) t) p) ↔
      ∃k : Nat,t=period*k+67 ∧ s (↑k-p)=1 := by
  rw [occupied]
  unfold period port
  constructor
  · rintro ⟨h,v⟩
    exact ⟨t/272,by omega,by rwa
      [show ↑(t/272:Nat)-p= -((272*p+64+244-↑t)/272) by omega]⟩
  rintro ⟨k,rfl,v⟩
  exact ⟨by omega,by rwa [show -((272*p+64+244-↑(272*k+67:Nat))/272)=↑k-p by omega]⟩

end Rule30.ForwardLoom.Forge.Drive
