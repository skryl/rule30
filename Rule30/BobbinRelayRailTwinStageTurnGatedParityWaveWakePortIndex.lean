import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortExterior

/-!
A finite encoder for any prescribed lower register word.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- Compile a lower word using the known half-period flip of each
new coordinate. No information from the debit arguments is used. -/
def index (x : Row) (o : Int) (T t : Nat) (w : Tape) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let k := index x o T t w n
    if read x o T (t+4*k) n=w n then k else k+2^n

variable {x : Row} {o : Int} {T t n : Nat}

theorem index_lt (x : Row) (o : Int) (T t : Nat) (w : Tape) (n : Nat) :
    index x o T t w n<2^n := by
  induction n with
  | zero => rw [index,Nat.pow_zero];omega
  | succ n ih =>
    rw [index,Nat.pow_succ]
    split <;> omega

theorem initialized (h : Drifted x o T) (l : since x o T n≤t) (w : Tape) :
    ∀i<n,read x o T (t+4*index x o T t w n) i=w i := by
  induction n with
  | zero => intro i w;omega
  | succ n ih =>
    rw [since] at l
    have z := ih (by omega)
    let k := index x o T t w n
    have b := roll h (n:=n) (t:=t+4*k) (by omega)
    intro i g
    rw [index]
    by_cases e : read x o T (t+4*k) n=w n
    · rw [if_pos e]
      rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|u
      · exact e
      exact z i u
    rw [if_neg e,Nat.mul_add,←Nat.add_assoc,←interval]
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|u
    · rw [b.2]
      cases a : read x o T (t+4*k) i <;> cases v : w i <;> simp [a,v] at e ⊢
    rw [b.1 _ u]
    exact z i u

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
