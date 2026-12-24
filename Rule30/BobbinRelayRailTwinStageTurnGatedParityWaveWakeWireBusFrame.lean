import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusPins

/-!
The gates fire in rank order and consecutive gates of either lane share a wire.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write Write.Face

def Frame (x : Row) (o : Int) (T t k n : Nat) :=
  ∀i≤n, Pins x (front o t k (lane x o T i)) (date x o T t k i)
    (incoming x o T t k i) (operand x o T t k i) (emitted x o T t k i)

variable {x : Row} {o : Int} {T t n : Nat}

theorem readySince (l : settledAt x o T n≤t) :
    since x o T (n+1)≤t := by unfold settledAt at l;omega

theorem frame (h : Drifted x o T) (l : settledAt x o T n≤t) (k : Nat) :
    Frame x o T t k n := by
  intro i u
  have m := ready (readySince l) i (by omega)
  have p : settledAt x o T n≤date x o T t k i := by unfold date;omega
  have w := (taps h i).2.2.2 (date x o T t k i) (Nat.le_trans m (by unfold date;omega))
  exact literal (location x o T t k i) (Write.actual w.2)
    (Write.Face.outputs h p i u) (result x o T t k i)

theorem ordered (h : Drifted x o T) {i j : Nat} (e : i<j) (t k : Nat) :
    date x o T t k i+1≤date x o T t k j := by
  have g := spaced h e
  unfold date delay
  omega

theorem geometry (h : Drifted x o T) {i j : Nat} (e : i<j)
    (u : lane x o T i=lane x o T j) (t k : Nat) :
    let m := hop x o T i j
    date x o T t k i+1+m=date x o T t k j ∧
    0<m ∧ rise (address x o T i) m=↑(address x o T j)-2 := by
  obtain ⟨a,_,b⟩ := Wire.length h e u
  refine ⟨?_,a,b⟩
  unfold date delay
  unfold lane at u
  unfold rise at b
  omega

/-- The earlier gate result is the west input on the same
eastbound characteristic as the later gate control. -/
theorem feed (h : Drifted x o T) {i j : Nat} (e : i<j)
    (u : lane x o T i=lane x o T j) (t k : Nat) :
    incoming x o T t k j=(emitted x o T t k i ^^
      mask x o (date x o T t k i+1) (address x o T i) (hop x o T i j)) := by
  obtain ⟨a,_,b⟩ := geometry h e u t k
  rw [result,←carry,a,b]
  rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
