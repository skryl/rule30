import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeTap

/-!
An increasing sequence of tap addresses for all power-of-two delays beginning at four ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int} {T p d e : Nat}

theorem stable (h : Tap x o T p d) (i : Nat) (w : i≤d) :
    Regular x o i (due T p d) (2*p) := by
  rcases Nat.eq_or_lt_of_le w with rfl|a
  · exact restored h.2.2.2
  exact regularTwice (h.2.2.1 i a)

theorem rise (a : Tap x o T p d) (b : Tap x o T (2*p) e) : d<e := by
  apply Nat.lt_of_not_ge
  intro g
  let r := max (due T p d) (due T (2*p) e)
  have y := disjoint b.2.2.2 (show due T (2*p) e≤r from Nat.le_max_right _ _)
  rw [changed,stable a e g r (Nat.le_max_left _ _)] at y
  simp at y

def period (m : Nat) := 2^(m+2)
def address (x : Row) (o : Int) (T m : Nat) := mark x o T (period m)

theorem twice (m : Nat) : period (m+1)=2*period m := by
  unfold period
  rw [Nat.pow_succ,Nat.mul_comm]

theorem taps (h : Drifted x o T) (m : Nat) :
    Tap x o T (period m) (address x o T m) := by
  apply active h (p:=period m)
  · exact Nat.pow_pos (by decide)
  rw [period,Nat.pow_add,show (2:Nat)^2=4 from rfl]
  omega

theorem increasing (h : Drifted x o T) (m : Nat) :
    address x o T m<address x o T (m+1) := by
  have b := taps h (m+1)
  rw [twice] at b
  exact rise (taps h m) b

theorem deep (h : Drifted x o T) (m : Nat) : m<address x o T m := by
  induction m with
  | zero => exact (taps h 0).1
  | succ m ih => exact Nat.lt_of_le_of_lt ih (increasing h m)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
