import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandSync

/-!
All initial rows use a common phase. Eight inverse steps add at most 544 sites to the exception.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem motif (o a : Int) :
    ∃i,i≤a ∧ a-64≤i ∧ band o i=false ∧ band o (i-1)=true ∧ band o (i-2)=false := by
  let i := a-((a-o+20)%65)
  refine ⟨i,by unfold i;omega,by unfold i;omega,?_⟩
  rw [band,band,band,show ((o-6-i)%65).toNat=14 by unfold i;omega,
    show ((o-6-(i-1))%65).toNat=15 by unfold i;omega,
    show ((o-6-(i-2))%65).toNat=16 by unfold i;omega]
  decide +kernel

theorem oneTick {x : Row} {o a : Int}
    (h : Same (Rule30.step x) (Rule30.step (band o)) a) : Same x (band o) (a-68) := by
  obtain ⟨i,l,q,m,n,p⟩ := motif (o+8) a
  rw [←moveBand] at m n p
  have z := force (band o) i m n p
  have e := force x i ((h i l).trans m) ((h _ (by omega)).trans n) ((h _ (by omega)).trans p)
  have f : x (i-4)=band o (i-4) := by rw [e.2,z.2,h _ (by omega)]
  have g : x (i-4+1)=band o (i-4+1) := by rw [show i-4+1=i-3 by omega,e.1,z.1]
  intro j b
  exact spreadWest h (by omega) f g j (by omega)

theorem reverseTail {x : Row} {o a : Int} (t : Nat)
    (h : Same (Rule30.run x t) (Rule30.run (band o) t) a) : Same x (band o) (a-68*↑t) := by
  induction t generalizing a with
  | zero => simpa [Rule30.run] using h
  | succ t ih =>
    rw [Rule30.run,Rule30.run,atBand] at h
    have q := oneTick h
    rw [←atBand] at q
    rw [show a-68*↑(t+1:Nat)=a-68-68*↑t by omega]
    exact ih q

theorem retreat {x : Row} {o a : Int} (h : Same (Rule30.run x 8) (band (o-1)) a) :
    Same x (band o) (a-544) := by
  rw [←backBand] at h
  exact reverseTail 8 h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
