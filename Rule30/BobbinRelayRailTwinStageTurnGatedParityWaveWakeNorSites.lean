import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorTied

/-!
The physical lanes at offsets two through seven obey the abstract transition laws.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def lane (x : Row) (o d : Int) : Tape := fun t => rail x o t d

def prime (T p : Nat) := T+p+2

def start (T p : Nat) := prime T p+p+1

variable {x : Row} {o d : Int} {T p : Nat}

theorem lanes (x : Row) (o d : Int) (T : Nat) :
    Cells (lane x o d) (lane x o (d+1)) (lane x o (d+2)) T :=
  fun t _ => tick x o t d

theorem block (x : Row) (o d : Int) (T : Nat) :
    Block (lane x o (d+2)) (lane x o (d+3)) (lane x o (d+4))
      (lane x o (d+5)) (lane x o (d+6)) (lane x o (d+7)) T := by
  refine ⟨?_,?_,?_,?_⟩
  · have q := lanes x o (d+2) T
    rw [show d+2+1=d+3 by omega,show d+2+2=d+4 by omega] at q
    exact q
  · have q := lanes x o (d+3) T
    rw [show d+3+1=d+4 by omega,show d+3+2=d+5 by omega] at q
    exact q
  · have q := lanes x o (d+4) T
    rw [show d+4+1=d+5 by omega,show d+4+2=d+6 by omega] at q
    exact q
  have q := lanes x o (d+5) T
  rw [show d+5+1=d+6 by omega,show d+5+2=d+7 by omega] at q
  exact q

theorem mirror (h : Toggle x o d T p) :
    Anti (lane x o (d+2)) (prime T p) p := by
  intro t u
  unfold prime at u
  obtain ⟨s,rfl⟩ : ∃s,t=s+1 := ⟨t-1,by omega⟩
  unfold lane
  rw [show s+1+p=s+p+1 by omega,Write.Face.copied h (by omega),
    Write.Face.copied h (by omega),(h s (by omega)).1]

theorem reset (h : Toggle x o d T p) :
    Reset (lane x o (d+2)) (lane x o (d+3)) (prime T p) := by
  intro t u
  unfold prime at u
  have w := tick x o t (d+1)
  rw [show d+1+1=d+2 by omega,show d+1+2=d+3 by omega,
    Write.Face.high h (by omega),Bool.true_xor] at w
  exact w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
