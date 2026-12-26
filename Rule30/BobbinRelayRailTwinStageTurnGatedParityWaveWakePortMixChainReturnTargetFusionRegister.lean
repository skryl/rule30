import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPlain
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionTandem

/-!
A generated zero test and a generated product write the same independently initialized register at consecutive visits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def dualGate (Y : Bool → Row) (o d : Int) (t m : Nat) (u v : Bool) :=
  ∀(i : Bool) (j : Nat),
    let x := frame (Y i) o d (epoch t (m+3)+(EpochFork.Bank.delay+12*j))
    let p := (↑(EpochFork.far u) : Int)
    let a := EpochFork.value (!i) j
    let z := rail (Y i) o (t+195) (d+30)
    z=isZero u v ∧ Tandem x u v a ∧
    x 65=u ∧ x (↑(EpochFork.address u))=v ∧ x p=a ∧
    Act (Carrier.ray x 1) p (a ^^ (u && v)) ∧
    Act (Carrier.ray x 7) p ((!a) ^^ z)

variable {Y : Bool → Row} {o d : Int} {t m : Nat} {u v : Bool}

theorem rawPair {x : Row} {a : Bool} (q : Tandem x u v a) :
    x 65=u ∧ x (↑(EpochFork.address u))=v ∧ x (↑(EpochFork.far u))=a := by
  have e := q.1.1
  have p := e.data.1
  rw [e.positions.2.1] at p
  exact ⟨e.same.1,p,raw q.1⟩

theorem dualGateRun (q : Dual Y o d t u v u v (Menu.code 0) m) :
    dualGate Y o d t m u v := by
  intro i j
  have r := tandemAt q (Menu.cleared u v) i j
  rw [Bool.xor_false] at r
  have z : rail (Y i) o (t+195) (d+30)=isZero u v := (q.1 i).2.2.1 isZero
  obtain ⟨a,b,c⟩ := rawPair r
  refine ⟨z,r,a,b,c,r.2.2.1,?_⟩
  have g (a : Bool) : ((!a) ^^ isZero u v)=(a ^^ (u || v)) := by
    unfold isZero
    cases a <;> cases (u || v) <;> rfl
  rw [z,g]
  exact r.2.2.2

variable {x : Row} {T n N r u' U : Nat} {a b : Tape} {f : Op} {w : Bool}
    {X : Bool → Bool → Bool → Row}

theorem operate
    (p : Panel X x o T n N r u' U a b f w (Menu.code 0) m (fun j _ => j) (fun _ v => v))
    (j v : Bool) :
    let d := (↑(address x o T n) : Int)
    let t := endAt (date N r+u') 0 U
    let z := origin N - biasAt (origin N) d (limit t m)
    dualGate (X j v) z d t m (j && v) (f (j && v) w) :=
  dualGateRun (p.1 j v).1

theorem setupGate (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u') (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c w m,6153≤m →
        Panel (team x o T n N r (u'+e) U c a b (fun _ v => v) w (Menu.code 0) m)
          x o T n N r (u'+e) U a b (fun _ v => v) w (Menu.code 0) m
            (fun j _ => j) (fun _ v => v) := by
  obtain ⟨U,q⟩ := landing z n
  obtain ⟨e,t,y⟩ := selectable (n:=n) z N r u'
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,A,B⟩ := y i j
  exact ⟨a,b,v,fun c w _ M => paired (g:=fun j _ => j) (h:=fun _ v => v) (k:=Menu.code 0)
    z l (by omega) q A B c (fun _ v => v) w (Menu.routes 0 (by decide)) M⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
