import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepGateCircuit

/-!
The intermediate and final writes are ordinary local updates. All the same samples on a miss are independent of the installed jobs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def middle (x : Row) (t q : Nat) (p : Bool) (s : Nat) :=
  layer x (due t q s+1) (q+1+index s p 2)

def Carries (x : Row) (t q : Nat) (p : Bool) (s : Nat) (job : Option Job) :=
  (∀v<5,pick x t q p s v=symbol job v) ∧
  pick x t q p s 2=job.isNone ∧
  (∀b,job=some b → middle x t q p s=(b.a || b.b)) ∧
  reply x t q p s=value job

theorem fires (x : Row) (t q : Nat) (p : Bool) (s : Nat) (job : Option Job)
    (u : ∀v<5,pick x t q p s v=symbol job v) : Carries x t q p s job := by
  refine ⟨u,(u 2 (by decide)).trans (truth job).1,?_,?_⟩
  · intro b l
    rw [l] at u
    let r := q+1+index s p 0
    have e (i : Nat) : q+1+index s p i=r+i := by unfold r index;omega
    have v : middle x t q p s=(pick x t q p s 2 ^^
        (pick x t q p s 1 || pick x t q p s 0)) := by
      unfold middle pick
      rw [e 2,Bank.update _ _ r,e 1]
    rw [v,u 0 (by decide),u 1 (by decide),u 2 (by decide)]
    simp [symbol,Bool.or_comm]
  rw [gate]
  rw [u 0 (by decide),u 1 (by decide),u 2 (by decide),u 3 (by decide),u 4 (by decide)]
  exact (truth job).2

def Same (x y : Row) (t q : Nat) (p : Bool) (s : Nat) :=
  (∀v<5,pick x t q p s v=pick y t q p s v) ∧
  middle x t q p s=middle y t q p s ∧
  reply x t q p s=reply y t q p s

theorem noChange {x y : Row} {t q s k F : Nat} {p : Bool}
    (h : Through x y F) (l : q+10*k<F) (e : s<k) : Same x y t q p s := by
  refine ⟨fun i g => ?_,?_,?_⟩ <;>
    apply h.ray <;> unfold index <;> cases p <;> simp <;> omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join.Gate
