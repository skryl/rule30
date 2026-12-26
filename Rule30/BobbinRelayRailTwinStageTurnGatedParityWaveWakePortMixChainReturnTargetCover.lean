import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetTakeoff

/-!
A finite compiler can extend the launch from the west independently of the active bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Keeps (y x : Row) (H : Int) := ∀i≥H,y i=x i

variable {x y z : Row} {H K o d : Int} {t s : Nat}

theorem Keeps.comp (h : Keeps y x H) (g : Keeps z y K) (l : K≤H) :
    Keeps z x H := fun _ a => (g _ (by omega)).trans (h _ a)

theorem Keeps.lane (h : Keeps y x H) (l : ↑t+H≤o-↑t+d) :
    rail y o t d=rail x o t d :=
  eastCone (z:=H-1) (fun _ a => h _ (by omega)) _ _ (by omega)

theorem Keeps.face (h : Keeps y x H) (l : H≤intercept o d t) :
    block y o d t=block x o d t := by
  unfold intercept at l
  rw [block,block,h.lane (by omega),h.lane (by omega),h.lane (by omega),h.lane (by omega)]

theorem Keeps.pair (h : Keeps y x H) (l : H≤intercept o d t-2) :
    wire y o d t=wire x o d t := by
  unfold intercept at l
  rw [wire,wire,h.lane (by omega),h.lane (by omega)]

theorem Keeps.rack (h : Keeps y x H) (l : H≤intercept o d t) :
    cells y o d t=cells x o d t := by
  rw [cells,cells,h.face l,h.face (by unfold intercept at *;omega),
    h.lane (by unfold intercept at *;omega)]

theorem below (p : ∀i<H,x i=y i) (a : Boundary x y H t) :
    ∀i<↑t+H,Rule30.run x t i=Rule30.run y t i := by
  induction t with
  | zero => exact fun i l => p i (by omega)
  | succ t ih =>
    have v := a t (Nat.lt_succ_self t)
    have b (i : Int) (l : i≤↑t+H+1) : Rule30.run x t i=Rule30.run y t i := by
      rcases (show i<↑t+H ∨ i=↑t+H ∨ i=↑t+H+1 by omega) with r|r|r
      · exact ih (fun j g => a j (by omega)) _ r
      · rw [r,v.1]
      rw [r,v.2]
    intro i l
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,
      b _ (by omega),b _ (by omega),b _ (by omega)]

theorem cover (a : Boundary x y H t) (z : Row) (l : K+2≤H) :
    Boundary (splice x H t z) (splice y H t z) K (t+1) := by
  have p : ∀i<H,splice x H t z i=splice y H t z i :=
    commonWest a (fun _ _ => rfl)
  have b : Boundary (splice x H t z) (splice y H t z) H t := by
    intro i g
    rw [preserved _ _ _ _ _ _ (by omega),preserved _ _ _ _ _ _ (by omega),
      preserved _ _ _ _ _ _ (by omega),preserved _ _ _ _ _ _ (by omega)]
    exact a i g
  intro i g
  have q := below (t:=i) p (fun j u => b j (by omega))
  exact ⟨q _ (by omega),q _ (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
