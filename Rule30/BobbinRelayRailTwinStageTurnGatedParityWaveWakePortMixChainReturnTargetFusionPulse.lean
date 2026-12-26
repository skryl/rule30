import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionDirect
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionExecution

/-!
One command sends a generated zero test, XOR an independent bit and a periodic polarity, down the long causal route. Later visits require no commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 400000

set_option exponentiation.threshold 7500

namespace Direct

theorem valid : Packed.Good 4 (Packed.evaluate 4 (fun _ => code)) (fun _ => true)
    (fun j => isZero (Packed.first j) (Packed.second j)) := by
  unfold Packed.Good
  decide +kernel

theorem routes : Routes code 44 (fun _ _ => true) isZero := by
  intro u v
  have a : ∀b v : Bool, Packed.index b v<4 ∧
      Packed.first (Packed.index b v)=b ∧ Packed.second (Packed.index b v)=v := by decide
  obtain ⟨l,g,h⟩ := a u v
  have r := Packed.inspect l valid
  rw [g,h] at r
  exact r

theorem aligned (u v : Bool) : Reaches code u v true (isZero u v) false := by
  unfold Reaches
  change cycleN (pattern (expanded u v) code 44) 2852 % 2^6180 = _ % 2^6180
  rw [levels,Nat.mod_mod]

variable {Y : Bool → Row} {o a : Int} {t m : Nat} {u v : Bool}

def Branch (y : Row) (o a : Int) (t m : Nat) (u v i : Bool) :=
  let z := rail y o (t+195) (a+30)
  z=isZero u v ∧ Fourth.Runs y o a t m true z (!i) ∧
    ∀j, let x := frame y o a (Fourth.start t m+12*j)
        let w := EpochFork.value (!i) j
        x 115=z ∧ x 6185=w ∧ Fourth.Link x (w ^^ z)

theorem branch (q : Dual Y o a t u v true (isZero u v) code m) (i : Bool) :
    Branch (Y i) o a t m u v i := by
  have r : Fourth.Runs (Y i) o a t m true (isZero u v) (!i) := by
    simpa only [Bool.not_false,Bool.true_xor] using Fourth.runs q (aligned u v) i
  have s : rail (Y i) o (t+195) (a+30)=isZero u v := (q.1 i).2.2.1 isZero
  simp only [Branch,s]
  refine ⟨True.intro,r,?_⟩
  intro j
  have h := r (2*j)
  rw [pairPeriod,show 6*(2*j)=12*j by omega] at h
  exact ⟨h.2.1.2.1,h.2.1.2.2.1,Fourth.link h.1⟩

variable {x : Row} {T n N r u' U : Nat} {b d : Tape} {f : Op} {w : Bool}
    {X : Bool → Bool → Bool → Row}

theorem operate
    (p : Panel X x o T n N r u' U b d f w code m (fun _ _ => true) isZero)
    (j v i : Bool) :
    let a := (↑(address x o T n) : Int)
    let t := endAt (date N r+u') 0 U
    let z := origin N - biasAt (origin N) a (limit t m)
    Branch (X j v i) z a t m (j && v) (f (j && v) w) i :=
  branch (p.1 j v).1 i

theorem setup (z : Drifted x o T) (l : 1≤N)
    (p : pause N n (address x o T n)≤u') (r : Nat) :
    ∃U,Landing x o T n U ∧ ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧
      ∀c f w m,6153≤m →
        Panel (team x o T n N r (u'+e) U c a b f w code m)
          x o T n N r (u'+e) U a b f w code m (fun _ _ => true) isZero := by
  obtain ⟨U,q⟩ := landing z n
  obtain ⟨e,t,y⟩ := selectable (n:=n) z N r u'
  refine ⟨U,q,e,t,?_⟩
  intro i j
  obtain ⟨a,b,v,A,B⟩ := y i j
  exact ⟨a,b,v,fun c f w _ M => paired (g:=fun _ _ => true) (h:=isZero) (k:=code)
    z l (by omega) q A B c f w routes M⟩

end Direct

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
