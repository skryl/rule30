import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandArchive

/-!
The growing register preserves all operands and instruction choices. One toggled bit has a permanent rightmost difference.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem unroll {cs ds : List Op} {u v : Nat}
    (l : cs.length=ds.length) (h : compute cs u=compute ds v) : cs=ds ∧ u=v := by
  induction cs generalizing ds u v with
  | nil =>
    cases ds with
    | nil => exact ⟨rfl,h⟩
    | cons d ds => simp at l
  | cons c cs ih =>
    cases ds with
    | nil => simp at l
    | cons d ds =>
      rw [compute,compute] at h
      obtain ⟨p,q⟩ := ih (by simpa using l) h
      obtain ⟨a,b⟩ := unpair q
      rw [a,b,p]
      exact ⟨rfl,rfl⟩

theorem permanent {cs ds : List Op} {u v : Nat} (k : Nat)
    (l : cs.length=ds.length)
    (h : ∀i : Nat, Rule30.run (launchWord cs u) (8*(cs.length+k)) (0-↑(cs.length+k:Nat)+↑i)=
      Rule30.run (launchWord ds v) (8*(ds.length+k)) (0-↑(ds.length+k:Nat)+↑i)) :
    cs=ds ∧ u=v := by
  apply unroll l
  apply injective k
  apply Nat.eq_of_testBit_eq
  intro i
  rw [←(release cs u k).2 i,←(release ds v k).2 i]
  exact h i

theorem separated (cs ds es : List Op) (m : Fin 5) (w t : Nat) :
    let a := launchWord (cs++⟨m,false⟩::ds) w
    let b := launchWord (cs++⟨m,true⟩::es) w
    let k := cs.length+1
    Split (Rule30.run a (8*k+t)) (Rule30.run b (8*k+t)) (↑t-↑k) := by
  have e := before cs (⟨m,false⟩::ds) w
  have g := before cs (⟨m,true⟩::es) w
  have z := exclusive e.1 g.1 (by
    intro i l
    have q : i=0-↑cs.length+↑(i+↑cs.length).toNat := by omega
    rw [q,e.2,g.2])
  dsimp only
  rw [Nat.mul_succ,Rule30.run_add,Rule30.run_add,Rule30.run_add,Rule30.run_add,
    show (↑t:Int)-↑(cs.length+1:Nat)=0-↑cs.length-1+↑t by omega]
  exact diverge z t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
