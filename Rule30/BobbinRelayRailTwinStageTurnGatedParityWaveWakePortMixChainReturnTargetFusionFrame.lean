import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetClockBank
import Rule30.BobbinLogicTailPrimeEpochForkTail
import Rule30.BobbinLogicTailPrimeEpochForkThird

/-!
Coordinate the generated offset D with the address-6 boundary of the period-three hierarchy.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Rule30.Transit.West (shift_ray)

def frame (x : Row) (o d : Int) (t : Nat) : Row :=
  Transit.West.shift (Carrier.ray x t) (o+d-6)

def wall (x : Row) (o d : Int) (t : Nat) := EpochFork.Holds (frame x o d t) 6 60

def terminalRow (o d : Int) (t : Nat) : Row := fun i =>
  let j := i+↑t-(o+d-6)
  if j<0 then EpochFork.stock j else (60:Nat).testBit j.toNat

def mount (x : Row) (o d : Int) (t : Nat) :=
  splice x (intercept o d t) t (terminalRow o d t)

variable {x : Row} {o d : Int} {s t : Nat}

theorem atFrame (x : Row) (o d : Int) (t : Nat) (i : Int) :
    frame x o d t i=rail x o t (d-6+i) := by
  rw [frame,Transit.West.shift,Carrier.ray,rail,show i+(o+d-6)-↑t=o-↑t+(d-6+i) by omega]

theorem later (x : Row) (o d : Int) (t i : Nat) :
    frame x o d (t+i)=Carrier.ray (frame x o d t) i := by
  rw [frame,frame,Carrier.add,shift_ray]

theorem mounted (x : Row) (o d : Int) (t : Nat) :
    Keeps (mount x o d t) x (intercept o d t) ∧ wall (mount x o d t) o d t := by
  have e (j : Int) (l : j<6) : frame (mount x o d t) o d t j =
      if j<0 then EpochFork.stock j else (60:Nat).testBit j.toNat := by
    rw [frame,Transit.West.shift,Carrier.ray,mount,terminal _ _ _ _ _ (by unfold intercept;omega),
      terminalRow,show j+(o+d-6)-↑t+↑t-(o+d-6)=j by omega]
  refine ⟨untouched _ _ _ _,fun j l => ?_,fun j l => ?_⟩
  · rw [e _ (by omega),if_pos (by omega)]
  rw [e _ (by omega),if_neg (by omega),show (↑j:Int).toNat=j by omega]

def three : Feed := fun i => (i%3==0,!(i%3==1))

theorem cycle (h : wall x o d t) : wall x o d (t+3) := by
  rw [wall,later]
  exact EpochFork.Holds.later (t:=3) (m:=6) (v:=60) h (by decide)
    (by unfold EpochFork.Covers;decide +kernel)

theorem triplet (h : wall x o d t) : Delivers x o d t three 3 := by
  have p : ∀i : Fin 3,
      let b := EpochFork.motion (EpochFork.exactBand 6 60) i.val
      b.mask.testBit 4=true ∧ b.mask.testBit 5=true ∧
        (b.bits.testBit 4,b.bits.testBit 5)=three i.val := by
    decide +kernel
  intro i l
  obtain ⟨u,v,w⟩ := p ⟨i,l⟩
  have a := (EpochFork.Holds.initial h).go i
  have g := (a.known 4 u)
  have z := (a.known 5 v)
  rw [←later,atFrame,show d-6+↑(4:Nat)=d-2 by omega] at g
  rw [←later,atFrame,show d-6+↑(5:Nat)=d-1 by omega] at z
  rw [wire,g,z]
  exact w

theorem sustained (h : wall x o d t) (n : Nat) : wall x o d (t+3*n) := by
  induction n with
  | zero => exact h
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact cycle ih

theorem permanent (h : wall x o d t) (r : Nat) : Delivers x o d t three r := by
  intro i _
  have q := triplet (sustained h (i/3)) (i%3) (by omega)
  rw [show t+3*(i/3)+i%3=t+i by omega,three,Nat.mod_mod] at q
  exact q

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
