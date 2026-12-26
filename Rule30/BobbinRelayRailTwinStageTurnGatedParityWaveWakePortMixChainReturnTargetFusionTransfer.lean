import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFrame

/-!
A width-116 transfer of two settled digits into an actual period-three register bank.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def march (a : Mask) (f : Feed) : Nat → Mask
  | 0 => a
  | i+1 => Decoder.grow (march a f i) (f i)

def translate (code : Nat) : Feed :=
  fun i => (code.testBit (2*i),code.testBit (2*i+1))

def arrive (u v : Bool) (code n : Nat) : Mask :=
  march (march (Decoder.scan (record u v) 100) (translate code) n) three 156

def Verified (a : Mask) (c h : Bool) :=
  (a.ones ||| a.zeros)%2^116=2^116-1 ∧
    a.ones%2^116=EpochFork.state c h >>> 6

variable {x : Row} {o d : Int} {t k n : Nat} {a : Mask} {u v c h : Bool} {f : Feed}

theorem marchSound (q : Fits x o d t 116 a) (p : Delivers x o d t f n) :
    Fits x o d (t+n) 116 (march a f n) := by
  induction n with
  | zero => exact q
  | succ i ih =>
    have z := Decoder.advance (ih (fun j l => p j (by omega)))
    rw [p i (by omega)] at z
    exact z

theorem enlarge (q : Fits x o d t 27 (record u v)) :
    Fits x o d t 116 (record u v) := by
  intro i l
  by_cases p : i<27
  · exact q _ p
  have e : (record u v).ones<2^27 ∧ (record u v).zeros<2^27 := by
    cases u <;> cases v <;> decide
  have m : 2^27≤(2:Nat)^i := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [accepts,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e.1 m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e.2 m),Bool.false_eq_true,false_implies,and_self]

theorem complete (p : wall x o d t) (r : Fits x o d t 116 a) (z : Verified a c h) :
    EpochFork.Holds (frame x o d t) 122 (EpochFork.state c h) := by
  refine ⟨p.west,?_⟩
  intro i l
  by_cases q : i<6
  · rw [p.known _ q]
    have e : EpochFork.state c h%2^6=60 := by cases c <;> cases h <;> decide
    rw [←e,Nat.testBit_mod_two_pow,decide_eq_true q,Bool.true_and]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 6≤i by omega)
  have b : j<116 := by omega
  have m := congrArg (fun w : Nat => w.testBit j) z.1
  have g := congrArg (fun w : Nat => w.testBit j) z.2
  dsimp only at m g
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true b,
    Bool.true_and,Nat.testBit_or] at m
  rw [Nat.testBit_mod_two_pow,decide_eq_true b,Bool.true_and,Nat.testBit_shiftRight] at g
  rw [atFrame,show d-6+↑(6+j:Nat)=d+↑j by omega,←g]
  have s := r j b
  cases e : a.ones.testBit j
  · rw [e,Bool.false_or] at m
    exact s.2 m
  exact s.1 e

theorem crossing (q : Fits x o d t 27 (record u v))
    (s : Delivers x o d t clock 100)
    (g : Delivers x o d (t+100) (translate k) n)
    (p : wall x o d (t+100+n))
    (z : Verified (arrive u v k n) c h) :
    EpochFork.Holds (frame x o d (t+100+n+156)) 122 (EpochFork.state c h) := by
  have e := Decoder.carried (enlarge q) s
  have y := marchSound e g
  exact complete (sustained p 52) (marchSound y (permanent p 156)) z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
