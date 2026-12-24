import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixCore

/-!
The twelfth lane eventually computes NAND every four ticks in the second packet format.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def pos (t k : Nat) := t+4*k

variable {x : Arm} {t p : Nat}

theorem blockStep (r : Runs x) (w : ∀k,Packet x true (t+4*k))
    (k : Nat) : x.rest (pos t (k+1))=sweep (x.rest (pos t k)) (x.a (pos t k)) := by
  rw [show pos t (k+1)=pos t k+4 by unfold pos;omega]
  exact (motion r (w k)).1

theorem reduced (r : Runs x) (w : ∀k,Packet x true (t+4*k))
    (k : Nat) (l : 3≤k) : thin (x.rest (pos t k))=true := by
  obtain ⟨m,rfl⟩ : ∃m,k=m+3 := ⟨k-3,by omega⟩
  rw [blockStep r w (m+2),blockStep r w (m+1),blockStep r w m]
  exact tighten _ _ _ _

theorem coreAt (r : Runs x) (h : Nor.Anti x.a 0 (8*p))
    (w : ∀k,Packet x true (t+4*k)) (k : Nat) (l : 4+2*p≤k) :
    x.rest (pos t (k+2))=core (x.a (pos t k)) (x.a (pos t (k+1))) := by
  obtain ⟨j,u,v,g⟩ : ∃j,3≤j ∧ j≤3+2*p ∧ x.a (pos t j)=true := by
    cases e : x.a (pos t 3) with
    | true => exact ⟨3,by omega,by omega,e⟩
    | false =>
      refine ⟨3+2*p,by omega,by omega,?_⟩
      rw [show pos t (3+2*p)=pos t 3+8*p by unfold pos;omega,h _ (by omega),e]
      rfl
  have y : j+1≤k := by omega
  clear l
  induction y with
  | refl =>
    rw [blockStep r w (j+2),blockStep r w (j+1),blockStep r w j,g]
    exact enter _ (reduced r w j u) _ _
  | @step k _ ih =>
    rw [blockStep r w (k+2),ih,update]

theorem highResult (r : Runs x) (h : Nor.Anti x.a 0 (8*p))
    (w : ∀k,Packet x true (t+4*k)) (k : Nat) (l : 4+2*p≤k) :
    high x (pos t (k+2)+2)=(!(x.a (pos t k) && x.a (pos t (k+1)))) := by
  have z : Packet x true (pos t (k+2)) := w _
  rw [(motion r z).2,coreAt r h w k l,nand]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
