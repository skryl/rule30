import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChoices

/-!
All actual arithmetic inputs generate the hypothesized four synchronized tracks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T n N : Nat}

theorem response (h : Drifted x o T) (l : 1≤N) (q : 1≤n)
    (r : Nat) (c u v : Bool) :
    let y := field x o T n N r c u v
    Runs y ∧ Nor.Anti y.a 0 (period n) ∧
    ∀k,y.a k=((observe x o (address x o T n) (warm x o T n N r) (period n)).a
      (k+step u) ^^ v) := by
  have g := contact h l q r u v c
  have e := ready (late x o T n N r u) n (Nat.lt_succ_self _)
  have f : Toggle x o (address x o T n) (time x o T n N r u) (period n) :=
    fun _ w => (taps h n).2.2.2 _ (Nat.le_trans e w)
  have a := follows (b:=v) f g.2.1.1 g.2.2
  have b := toggled f g.2.1.1 a
  refine ⟨(valid b).1,(valid b).2,?_⟩
  intro k
  refine (sensor f b a k).trans ?_
  dsimp only [observe,Nor.prime,time]
  rw [show warm x o T n N r+step u+period n+2+k=
    warm x o T n N r+period n+2+(k+step u) by omega]

theorem sources (h : Drifted x o T) (l : 1≤N) (q : 1≤n)
    (r : Nat) (c : Bool) : Sources (field x o T n N r c) (period n) := by
  refine ⟨fun u v => (response h l q r c u v).1,
    fun u v => (response h l q r c u v).2.1,?_⟩
  intro u v t
  rw [(response h l q r c u v).2.2,(response h l q r c false false).2.2,
    Bool.xor_false]
  rfl

theorem outputs (h : Drifted x o T) (l : 1≤N) (q : 1≤n) (r : Nat) (c : Bool) :
    let X := field x o T n N r c
    Seen X Arm.b ∨ Seen X low ∨ Seen X high := by
  have a := sources h l q r c
  have e : period n=8*2^(n-1) := by
    rw [interval,show 8=4*2 from rfl,Nat.mul_assoc,←Nat.pow_succ',
      show (n-1).succ=n by omega]
  rw [e] at a
  exact chosen a

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix
