import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLoopCycle

/-! A highest one persists. An empty eastern register gets a high
from the command, so even it gains exactly nine bits at every turn. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {n : Nat} (a : Control n) (q : Fin n)

def Width (w k : Nat) :=
  (∀i≥k,w.testBit i=false) ∧ (0<k → w.testBit (k-1)=true)

theorem first (c : Op) : (token c).testBit 8=true := by
  have h : ∀m : Fin 5,∀u : Bool,(token ⟨m,u⟩).testBit 8=true := by decide +kernel
  exact h c.m c.u

theorem edge {w k : Nat} (h : Width w k) : Top (boot a q w) (↑k-1) := by
  have b := lands a q w
  constructor
  · by_cases z : k=0
    · subst k
      have j := read (place a q (seed w)) 8 (by decide)
      exact j.trans (first _)
    rw [show (↑k:Int)-1=0+↑(k-1:Nat) by omega]
    exact (b _).trans (h.2 (by omega))
  intro i l
  rw [show i=0+↑i.toNat by omega]
  exact (b _).trans (h.1 _ (by omega))

theorem width {w k : Nat} (h : Width w k) (t : Nat) :
    Width (compute (trace a q t) w) (k+9*t) := by
  have g := (invariant a q w t).2
  have z := speed (edge a q h) (8*t)
  constructor
  · intro i l
    rw [←g]
    exact z.2 _ (by omega)
  intro l
  rw [←g,show (0:Int)-↑t+↑(k+9*t-1:Nat)=↑k-1+↑(8*t:Nat) by omega]
  exact z.1

theorem finite (w : Nat) (i : Nat) (e : w≤i) : boot a q w (↑i)=false := by
  have b := lands a q w i
  rw [Int.zero_add] at b
  rw [boot,b]
  have l : i<2^i := Nat.lt_two_pow_self
  exact Nat.testBit_lt_two_pow (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Loop
