import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSignal

/-! A two-counter trace read by external moving probes. Each validated position gives a unique numerical configuration and a fixed-offset raw alarm. Unbounded probe separation is essential to this timing construction. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

theorem recovers {m : Nat} {v w : Two.Ray.State m} (g : code v=code w) : v=w := by
  have e : v.pc.val=m ↔ w.pc.val=m := by rw [←marked,←marked,g]
  by_cases k : v.pc.val=m
  · have t := e.mp k
    rw [finalCode k,finalCode t] at g
    have l : 0<Two.Residue.radix m := by unfold Two.Residue.radix;omega
    have h := Two.Prime.factors (Nat.eq_of_mul_eq_mul_left l g)
    have b : v.pc=w.pc := Fin.ext (k.trans t.symm)
    cases v;cases w
    simp only [Two.Config.mk.injEq] at *
    exact ⟨b,h⟩
  rw [ordinaryCode k,ordinaryCode (mt e.mpr k)] at g
  exact Two.Residue.injective (Nat.add_right_cancel g)

variable (p : Two.CM.Table) (s : Two.CM.State)

def observer (p : Two.CM.Table) := table (Two.CM.program p)

theorem sharedWest (z : Nat) :
    seed p s (407-↑z)=film (constant (observer p).d) 0 z := west ..

theorem periodicInput :
    let d := (observer p).d
    let i := code (Two.CM.start p s)
    let y := seed p s
    (∀z,y (407-↑(period d+z:Nat))=y (407-↑z)) ∧
    (∀z>↑(12186+2932*length i:Nat),y z=false) :=
  ⟨(shared (observer p).pos _).1,east _ _⟩

theorem trace (n : Nat) :
    let y := seed p s
    let M := observer p
    let c := iterateSource (Two.CM.next p) s n
    let v := code (Two.CM.start p c)
    ∃u : Point,Reached y M n u ∧ n≤u.1 ∧
      (∀u',Reached y M n u' → u'=u) ∧
      admits (move y u) M.d v ∧
      (∀k≤v,Rule30.run y (u.1+15*k) (↑(u.1+15*k:Nat)+408-↑u.2)=(k != v)) ∧
      (signal (move y u) M.d ↔ Two.CM.finished p c) := by
  let M := observer p
  have g : admits (seed p s) M.d (code (Two.CM.start p s)) := starts ..
  obtain ⟨u,r⟩ := arrive (M:=M) g n
  have t := invariant (labels p) g r
  have v := count g r
  have l := flags (labels p) g r
  rw [Two.CM.run] at t l
  rw [show M=table (Two.CM.program p) by rfl,simulate (labels p),Two.CM.run] at v
  exact ⟨u,r,(law g r).1,fun _ h => unique g h r,t,v,l.trans (Two.CM.simulate ..).2⟩

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
