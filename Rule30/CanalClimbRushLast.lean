import Rule30.CanalClimbClock
import Rule30.WatchHeadCanalEdge

/-! Identify the exact 200 sites of the idle row one cycle
before its last repair. The unused eastern tail is still blank. -/

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

def idle := 0xf1eb6dfc970e1b72ef0f0976583e1352db3117866bfd8a529c
def after := 0xf09a96d988bc335fec5294e3cfe56f7b9a381e908475a6117ce74a

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

theorem lastCycle (b : Int) :
    run (lay b 0 idle) 16=lay (b+123) 0 base := by
  have h : inspect (fun _ z => z==after) 16 0 idle=true := by decide +kernel
  obtain ⟨_,z,w,e⟩ := inspected h b
  rw [beq_iff_eq] at w
  subst z
  rw [e]
  have l : Lower (lay b (0+16) after) (b+123) 0 := by
    have t := (lower b (0+16) after).phase (by decide : (0+16)%13=(0+3)%13)
    have g := MovingLink.Course.extend (p:=0) 3 t
    have v : ∀ i : Fin (41*3),after.testBit i.val=ground 0 (41*3-1-i.val) :=
      by decide +kernel
    apply g.mpr
    intro i
    rw [upper,v i]
  funext i
  by_cases u : i≤b+123
  · obtain ⟨r,rfl⟩ : ∃ r : Nat,i=b+123-↑r := ⟨(b+123-i).toNat,by omega⟩
    rw [l,lower]
  obtain ⟨r,rfl⟩ : ∃ r : Nat,i=b+123+1+↑r := ⟨(i-b-124).toNat,by omega⟩
  rw [upper,show b+123+1+↑r=b+1+↑(123+r:Nat) by omega,upper,
    ←Nat.testBit_shiftRight,show after >>> 123=base by decide +kernel]

theorem last (n : Nat) :
    run (stock (n+1)) (16*n)=lay (edge n) 0 idle := by
  have l : Edge.Finite (stock (n+1)) :=
    ⟨107*↑(n+1:Nat)+93,fun i h => clear (n:=n+1) (u:=0) (by omega) (by omega)⟩
  have r : Edge.Finite (lay (edge n) 0 idle) := by
    refine ⟨edge n+200,?_⟩
    intro i hi
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=edge n+1+↑j := ⟨(i-edge n-1).toNat,by omega⟩
    rw [upper]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide +kernel : idle<2^200)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  apply Edge.unique (t:=16) (l.run _) r
  rw [←run_add,show 16*n+16=16*(n+1) by omega,finish,lastCycle,
    show edge (n+1)=edge n+123 by unfold edge;omega]

end Rule30.CanalClimb.Rush
