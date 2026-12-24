import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusFrame

/-!
One tick-zero change reverses the controls and results throughout one lane in a frame.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o a : Int} {T t k n : Nat}

theorem ray (x : Row) (a : Int) (s : Nat) :
    Rule30.run (flipAt x a) s (↑s+a)=(!Rule30.run x s (↑s+a)) ∧
    ∀j : Int, ↑s+a<j → Rule30.run (flipAt x a) s j=Rule30.run x s j := by
  have w := depart x 0 s (a+2*↑s)
  rw [show point 0 s (a+2*↑s)=a by unfold point;omega] at w
  constructor
  · rw [show ↑s+a=0-↑s+(a+2*↑s) by omega]
    exact w.2
  intro j v
  have r := w.1 (j+↑s) (by omega)
  rw [rail,rail,show 0-↑s+(j+↑s)=j by omega] at r
  exact r.symm

theorem switch {s : Nat} {b c y : Bool} (e : Pins x a s c b y) :
    Pins (flipAt x a) a s (!c) b (!y) := by
  obtain ⟨u,z,v,w,h,l⟩ := e
  have g := ray x a s
  have f := ray x a (s+1)
  rw [show ↑(s+1 : Nat)+a=↑s+1+a by omega] at f
  unfold Pins
  rw [g.1,f.1,g.2 _ (by omega),g.2 _ (by omega),f.2 _ (by omega),u,z,v,w,h,l]
  cases c <;> cases b <;> decide

theorem splice (r : Frame x o T t k n) (p : Nat) :
    let a := front o t k p
    ∀i≤n, lane x o T i=p →
      Pins (flipAt x a) a (date x o T t k i)
        (!(incoming x o T t k i)) (operand x o T t k i) (!(emitted x o T t k i)) := by
  intro _ i u e
  have d := switch (r i u)
  rw [e] at d
  exact d

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
