import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockWall

/-!
One fixed western period, a single literal low input and a live pair of digits counting down without a horizon.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def launch (f : Op) (w b : Bool) (y : Tape) (n : Nat) : Row := fun i =>
  if i<0 then supply f w (-1-i).toNat
  else if i<2 then true else if i=2 then false else if i=3 then b
  else if i<↑n+4 then y (i-4).toNat else false

theorem launchExteriors (f : Op) (w b : Bool) (y : Tape) (n : Nat) :
    let x := launch f w b y n
    (∀i : Nat,384≤i → x (-1-↑i)=tail.testBit (i%32)) ∧
      (∀i : Int,(↑n : Int)+4≤i → x i=false) ∧ block x 0 0 0=home b ∧ west x (-1) 0=supply f w := by
  intro x
  have a : west x (-1) 0=supply f w := by
    funext i
    unfold west rail x launch
    rw [Rule30.run,if_pos (by omega),
      show (-1-((-1:Int)-↑(0:Nat)+ -↑i)).toNat=i by omega]
  refine ⟨?_,?_,?_,a⟩
  · intro i l
    have u := congrFun a i
    rw [west,rail,Rule30.run,show -1-↑(0:Nat)+ -↑i= -1-↑i by omega] at u
    exact u.trans (uniform f w i l)
  · intro i l
    unfold x launch
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

variable {x : Row} {f : Op} {w b : Bool}

theorem every (a : west x (-1) 0=supply f w) (k : Nat) :
    Delivers x 0 0 100 clock k := by
  have m (i : Nat) : west x (-1) (100+i)=west x (-1) (100+i%5) := by
    have r (j : Nat) : west x (-1) (100+j)=west x (-1) (105+j) := by
      induction j with
      | zero => exact restored a
      | succ j ih =>
        rw [←Nat.add_assoc,←Nat.add_assoc,Wave.shift,Wave.shift,ih]
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<5
      · rw [Nat.mod_eq_of_lt h]
      rw [show 100+i=105+(i-5) by omega,←r,ih (i-5) (by omega),
        show (i-5)%5=i%5 by omega]
  intro i _
  rw [pairWire,m,←pairWire,samples a _ (by omega),(certificate f w).2.1 ⟨i%5,by omega⟩]
  simp [clock,Nat.mod_mod]

theorem atHundred (a : west x (-1) 0=supply f w) (h : block x 0 0 0=home b) :
    Fits x 0 0 100 27 (record b (f b w)) := by
  have p : Delivers x 0 0 0 (loadFeed (encode f w)) 10 := by
    intro i l
    rw [Nat.zero_add,samples a _ (by omega)]
    exact (certificate f w).2.2.1 ⟨i,l⟩
  have q := ready h p
  have e : Delivers x 0 0 (0+10) (fun i => command (control f w) (10+i)) 90 :=
    fun i l => samples a (10+i) (by omega)
  have r := driven (beginAt q) e
  rw [(certificate f w).2.2.2 b] at r
  exact r

theorem autonomous (f : Op) (w b : Bool) (y : Tape) (n : Nat) :
    let x := launch f w b y n
    (∀i : Nat,384≤i → x (-1-↑i)=tail.testBit (i%32)) ∧
      (∀i : Int,(↑n : Int)+4≤i → x i=false) ∧ rail x 0 0 3=b ∧
      Digits x 0 0 100 b (f b w) ∧
      ∀j,∃u v,number u v=(number b (f b w)+3*j)%4 ∧ Digits x 0 0 (100+5*j) u v := by
  intro x
  obtain ⟨l,r,g,z⟩ := launchExteriors f w b y n
  have q := atHundred z g
  refine ⟨l,r,congrArg Block.y g,digits q,?_⟩
  intro j
  obtain ⟨u,v,e,p⟩ := countdown q (every z (5*j))
  exact ⟨u,v,e,digits p⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown
