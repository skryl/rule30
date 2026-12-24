import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightMasks

/-!
Simultaneous proof over all local assignments using packed masks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem large : ∀i : Fin 12, confirms 9 sets setRank i.val=ones side := by
  decide +kernel

theorem verified {w : Nat} (h : w<side) : certificate w=true := by
  have q := bounds ⟨w%512,by omega⟩
  have su : useRank (w%64)<6 := by
    rw [useRank]
    have v : useRank (w%512)<6 := q.1
    rw [useRank] at v
    rw [show (w%64)%64=(w%512)%64 by omega]
    exact v
  have ss : setRank (w%512)<12 := q.2
  have a := confirmsBit h 6 (by decide) uses useRank _ (small ⟨_,su⟩) rfl
  have b := confirmsBit h 9 (by decide) sets setRank _ (large ⟨_,ss⟩) rfl
  rw [show 2^6=64 from rfl] at a
  rw [show 2^9=512 from rfl] at b
  have p := paired (u:=w%64) (v:=w) (by omega)
  have z := paired (u:=w%512) (v:=w) (by omega)
  rw [certificate,Bool.and_eq_true]
  constructor
  · rw [uses,useRank,useRank]
    rw [uses,useRank,useRank,p.1,p.2,Nat.mod_mod,Nat.mod_mod] at a
    exact a
  rw [sets,setRank,setRank]
  rw [sets,setRank,setRank,z.1,z.2,Nat.mod_mod,Nat.mod_mod] at b
  exact b

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
