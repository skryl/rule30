import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetBinaryPanel

/-!
Ten updates compute the selected gate on the loaded accumulator and operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o d : Int} {t : Nat} {b w k u v : Bool} {f : Op}

theorem contents (a : Selects x o d t f) (h : cells x o d t=loaded b w) :
    ∃u v,strip x o t 24 (d-13)=packet f b w u v := by
  simp only [cells,block,loaded,home,Rack.mk.injEq,Block.mk.injEq] at h
  refine ⟨rail x o t (d+9),rail x o t (d+10),?_⟩
  unfold Selects at a
  rw [show (24:Nat)=13+11 by decide,appendStrip,a,packet,show d-13+↑(13:Nat)=d by omega]
  congr 1
  simp only [strip,List.cons.injEq,and_true]
  obtain ⟨⟨l,m,n,j⟩,⟨c,e,f,g⟩,i⟩ := h
  rw [show d+1+1=d+2 by omega,show d+2+1=d+3 by omega,
    show d+3+1=d+4 by omega,show d+4+1+1=d+4+2 by omega,
    show d+4+2+1=d+4+3 by omega,show d+4+3+1=d+8 by omega,
    show d+8+1=d+9 by omega,show d+9+1=d+10 by omega]
  exact ⟨l,m,n,j,c,e,f,g,i,rfl,rfl⟩

theorem sent (a : Selects x o d t f) (h : cells x o d t=loaded b w) :
    ∃u v,strip x o (t+1) 22 (d-11)=signal f b (b ^^ w) u v := by
  obtain ⟨r,s,e⟩ := contents a h
  refine ⟨w || r,w ^^ (r || s),?_⟩
  rw [show d-11=d-13+2 by omega,front_strip,e,firstWrite]

/-- Intervening on the one XOR write k would change the second
    argument of the subsequent physical gate. -/
theorem consumed (a : strip x o (t+1) 22 (d-11)=signal f b k u v) :
    monitor x (intercept (o+7) d (t+10)) (t+1) 9=reference f ∧
      block x (o+7) d (t+10)=home (f b (b ^^ k)) := by
  have e := snapshot x o (d-11) (t+1) 9
  rw [a,route,show intercept o (d-11) (t+1)=intercept (o+7) d (t+10)
    by unfold intercept;omega,show d-11+2*↑(9:Nat)=d+7 by omega] at e
  exact ⟨congrArg Prod.fst e.symm,contact (congrArg Prod.snd e.symm)⟩

theorem transfer (a : Selects x o d t f) (h : cells x o d t=loaded b w) :
    monitor x (intercept (o+7) d (t+10)) (t+1) 9=reference f ∧
      block x (o+7) d (t+10)=home (f b w) := by
  obtain ⟨u,v,q⟩ := sent a h
  have z := consumed q
  rw [←Bool.xor_assoc,Bool.xor_self,Bool.false_xor] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary
