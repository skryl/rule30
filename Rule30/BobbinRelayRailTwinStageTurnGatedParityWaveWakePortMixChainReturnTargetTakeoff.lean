import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFlight

/-!
One unmodified update writes the target. Five further updates carry it to the new reset.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t : Nat} {b w : Bool}

def Edge (x : Row) (o d : Int) (t : Nat) :=
  Saw x o (d-5) t true ∧ rail x o t (d-3)=false ∧
    rail x o t (d-2)=true ∧ rail x o t (d-1)=false

theorem takeoff (a : Edge x o d t) (h : cells x o d t=loaded b w) :
    ∃u v,strip x o t 16 (d-5)=loadedStrip b w u v := by
  simp only [cells,block,loaded,home,Rack.mk.injEq,Block.mk.injEq] at h
  refine ⟨rail x o t (d+9),rail x o t (d+10),?_⟩
  simp only [strip,loadedStrip,List.cons.injEq,and_true]
  obtain ⟨⟨p,q⟩,r,s,z⟩ := a
  obtain ⟨⟨l,m,n,j⟩,⟨c,e,f,g⟩,i⟩ := h
  rw [show d-5+1+1=d-3 by omega,show d-3+1=d-2 by omega,show d-2+1=d-1 by omega,
    show d-1+1=d by omega,show d+1+1=d+2 by omega,show d+2+1=d+3 by omega,
    show d+3+1=d+4 by omega,show d+4+1+1=d+4+2 by omega,
    show d+4+2+1=d+4+3 by omega,show d+4+3+1=d+8 by omega,
    show d+8+1=d+9 by omega,show d+9+1=d+10 by omega]
  exact ⟨p,q,r,s,z,l,m,n,j,c,e,f,g,i,rfl,rfl⟩

theorem transfer (a : Edge x o d t) (h : cells x o d t=loaded b w) :
    Path x o d t ∧ block x (o+7) d (t+6)=home (b ^^ w) := by
  obtain ⟨u,v,l⟩ := takeoff a h
  have e := front_strip x o t 14 (d-5)
  rw [l,send_bit,show d-5+2=d-3 by omega] at e
  exact arrival e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
