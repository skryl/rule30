import Rule30.CouplerStripeSelectBankVotePivotResult

/-! A narrow westward strip bounds the scan and its
first CNOT wait. The field itself supplies the high cells used
in those bounds. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 3000000
open Switch.Register (right Shared)
attribute [local irreducible] Switch.Register.right Carrier.ray

open Carrier (ray)

def sample (t j : Nat) :=
  (Select.evolve (word true true true true <<< 64) t).testBit (64+j-2*t)

theorem replay (t j : Nat) (h : t≤32) : ray (Depth.base true) t j=sample t j := by
  have g : Select.Match (Depth.base true) (-64) (word true true true true <<< 64)
      (65+j+2*t) := by
    intro i _
    rw [Depth.base,seed,Nat.testBit_shiftLeft]
    by_cases e : 64≤i
    · rw [if_pos (by omega),decide_eq_true e,Bool.true_and,
        show (-64+↑i:Int).toNat=i-64 by omega]
    rw [if_neg (by omega),decide_eq_false e,Bool.false_and]
  have z := Select.sound g t (64+j-2*t) (by omega)
  rw [Switch.Register.west,show (-64:Int)+↑(64+j-2*t:Nat)+2*↑t=↑j by omega] at z
  exact z

theorem block : ∀i : Fin 23,sample 32 i.val=sample 28 i.val := by decide +kernel

theorem four (t : Nat) (l : 28≤t) (i : Int) (u : i≤22) :
    ray (Depth.base true) (t+4) i=ray (Depth.base true) t i := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    by_cases e : t+1=28
    · rw [e]
      by_cases h : i<0
      · rw [Depth.blank _ _ _ h,Depth.blank _ _ _ h]
      rw [show i=↑i.toNat by omega,replay _ _ (by decide),replay _ _ (by decide)]
      exact block ⟨i.toNat,by omega⟩
    have a := ih (by omega)
    rw [show t+1+4=t+4+1 by omega,Carrier.advance _ (t+4) i,Carrier.advance _ t i,
      a _ (by omega),a _ (by omega),a i u]

theorem border (t : Nat) (l : 28≤t) (u : t%4=0) : ray (Depth.base true) t 22=true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t=28
    · rw [e]
      exact (replay 28 22 (by decide)).trans (by decide +kernel)
    have h := four (t-4) (by omega) 22 (by decide)
    rw [show t-4+4=t by omega] at h
    exact h.trans (ih (t-4) (by omega) (by omega) (by omega))

theorem early : ∀i : Fin 21, sample (11+i.val) 9=true ∧
    (sample (11+i.val) 10=true ∨ sample (11+i.val) 11=true ∨ sample (11+i.val) 12=true) := by
  decide +kernel

theorem near (t : Nat) (l : 11≤t) :
    ray (Depth.base true) t 9=true ∧ ∃i : Int,10≤i ∧ i≤12 ∧ ray (Depth.base true) t i=true := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t<32
    · obtain ⟨a,b⟩ := early ⟨t-11,by omega⟩
      dsimp only at a b
      rw [show 11+(t-11)=t by omega] at a b
      refine ⟨(replay t 9 (by omega)).trans a,?_⟩
      rcases b with b|b|b
      · exact ⟨10,by decide,by decide,(replay t 10 (by omega)).trans b⟩
      · exact ⟨11,by decide,by decide,(replay t 11 (by omega)).trans b⟩
      exact ⟨12,by decide,by decide,(replay t 12 (by omega)).trans b⟩
    obtain ⟨a,i,b,c,f⟩ := ih (t-4) (by omega) (by omega)
    have r := four (t-4) (by omega)
    rw [show t-4+4=t by omega] at r
    exact ⟨(r _ (by decide)).trans a,i,b,c,(r _ (by omega)).trans f⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise
