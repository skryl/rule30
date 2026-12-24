import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusSplice

/-!
Two frames agree on the entire earlier trace and split on a fresh operand.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Offset z in the moving frame, e ticks from frame start. The two
incoming controls use offsets 0 and 1. The operands use 2 and 3. -/
def strip (x : Row) (o : Int) (t k e : Nat) (z : Int) :=
  Rule30.run x (t+4*k+e) (↑(t+4*k+e : Nat)+front o t k 0+z)

def Fresh (x : Row) (o : Int) (T t k n : Nat) :=
  (∀e : Nat,∀z : Int,2*↑e+z<↑(address x o T n)+2 →
    strip x o t (k+2^n) e z=strip x o t k e z) ∧
  (∀e : Nat,∀z : Int,2*↑e+z=↑(address x o T n)+2 →
    strip x o t (k+2^n) e z=(!strip x o t k e z))

variable {x : Row} {o : Int} {T t n : Nat}

theorem westward (h : Drifted x o T) (l : readyAt x o T n≤t)
    (d : Int) (u : d<↑(address x o T n)) :
    rail x o (t+period n) d=rail x o t d := by
  by_cases g : 0≤d
  · rw [show d=↑d.toNat by omega]
    exact (taps h n).2.2.1 _ (by omega) _ l
  have a : T≤t := by unfold readyAt due at l;omega
  rw [show d= -↑(-d).toNat by omega,(sustained h (by omega : T≤t+period n)).2,
    (sustained h a).2,Wave.phase (t+period n),interval,
    show (t+4*2^n)%4=t%4 by omega,←Wave.phase t]

theorem offset (x : Row) (o : Int) (t k e : Nat) (z : Int) :
    strip x o t k e z=rail x o (t+4*k+e) (2*↑e+z-2) := by
  unfold strip front rail
  congr 1
  omega

theorem fresh (h : Drifted x o T) (l : readyAt x o T n≤t) (k : Nat) :
    Fresh x o T t k n := by
  have w (e : Nat) : t+4*(k+2^n)+e=t+4*k+e+period n := by rw [interval];omega
  constructor <;> intro e z u <;> rw [offset,offset,w]
  · exact westward h (n:=n) (by omega) _ (by omega)
  rw [show 2*↑e+z-2=↑(address x o T n) by omega]
  exact ((taps h n).2.2.2 (t+4*k+e) (by unfold readyAt at l;omega)).1

theorem prior (h : Fresh x o T t k n) :
    ∀e<delay x o T n,∀z : Int,z≤3 →
       strip x o t (k+2^n) e z=strip x o t k e z := by
  intro e u z v
  unfold delay at u
  exact h.1 e z (by omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
