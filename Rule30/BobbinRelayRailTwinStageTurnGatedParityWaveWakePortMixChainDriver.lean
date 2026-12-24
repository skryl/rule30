import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainRetain

/-!
Uniform synthesis from one reference member of the two debit alternatives.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The compiler uses the west data of y, never the debit of x. -/
def driver (x y : Row) (o d : Int) (s : Nat) (f : Plan) (m : Nat) :=
  copy x y o d s (code (rail y o s (d-4)) f) (length m)

variable {x y : Row} {o d : Int} {s t m : Nat} {f : Plan}

theorem copied (h : Shared x y o d t (intercept o d s)) (l : t≤s)
    (g : rail x o s (d+1)=true) (f : Plan) (m : Nat) :
    Works (driver x y o d s f m) x o d s f m := by
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le l
  have v : rail x o s (d-4)=rail y o s (d-4) := by
    rw [e]
    exact stays h.1 k _ (by omega)
  refine works ?_ g ?_
  · rw [v]
    exact uniform h l _ _
  intro t a w
  exact suffix _ _ _ _ _ _ _ _ _ w

theorem agreement (h : Shared x y o d t (intercept o d s)) (f : Plan) (m : Nat) :
    Agrees (driver x y o d s f m) (driver y y o d s f m) o o t t (d-1) :=
  together h _ _ _

theorem background (h : Shared x y o d t (intercept o d s)) (f : Plan) (m : Nat)
    (q : Int) (l : q≤intercept o d s+2*↑t) :
    driver x y o d s f m q=driver y y o d s f m q :=
  sharedEdit x y _ _ _ _ _ (h.2 _ l)

theorem confined (x y : Row) (o d : Int) (s : Nat) (f : Plan) (m : Nat)
    (q : Int) (l : q<line (intercept o d s) (length m) ∨ intercept o d s≤q) :
    driver x y o d s f m q=x q := finite x _ _ _ _ _ l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
