import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetLoad

/-!
The accumulator and a separate initialized target make a two-bit counter while unforced.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def cycle : Nat → Bool → Bool → Rack
  | 0,b,w => loaded b w
  | i+1,b,w => cycle i (!b) (b ^^ w)

theorem full (b w : Bool) (n : Nat) : cycle (4*n) b w=loaded b w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,cycle,cycle,cycle,cycle]
    cases b <;> cases w <;> exact ih

variable {x : Row} {o d : Int} {t s m k : Nat} {f : Plan} {r b w : Bool}

/-- Every tick is an actual controlled write. The high digit is not
    supplied again during these updates. -/
theorem count (a : cells x o d t=loaded b w)
    (p : ∀i<k,wire x o d (t+i)=(false,false)) :
    ∀j≤k,cells x o d (t+j)=cycle j b w := by
  intro j l
  induction j generalizing t b w k with
  | zero => exact a
  | succ j ih =>
    have v : cells x o d (t+1)=loaded (!b) (b ^^ w) := by
      have e : wire x o d t=(false,false) := p 0 (by omega)
      rw [next,a,e,pass]
    rw [show t+(j+1)=t+1+j by omega,cycle]
    apply ih (k:=j) v _ (Nat.le_refl _)
    intro i u
    rw [show t+1+i=t+(i+1) by omega,p _ (by omega)]

theorem coast (h : Delivers x o d s (code r f) (length m))
    (l : k≤m) (q : ∀j,k≤j → j<m → f j=Bool.not)
    (a : cells x o d (s+length k)=loaded b w) :
    ∀i≤3*(m-k),cells x o d (s+length k+i)=cycle i b w := by
  apply count a
  intro i u
  have z := listed r f (k+i/3) (i%3) (by omega)
  rw [show s+length k+i=s+(length (k+i/3)+i%3) by unfold length;omega,
    h _ (by unfold length;omega),z,q _ (by omega) (by omega)]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
