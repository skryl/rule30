import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeExact

/-!
Every finite tap window becomes a cyclic register sampled once every four ticks. Width is an observation parameter and is absent from the input compiler.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def readyAt (x : Row) (o : Int) (T m : Nat) :=
  due T (period m) (address x o T m)
def read (x : Row) (o : Int) (T t : Nat) : Tape :=
  fun m => rail x o t (address x o T m)
def since (x : Row) (o : Int) (T : Nat) : Nat → Nat
  | 0 => T
  | n+1 => max (since x o T n) (readyAt x o T n)

variable {x : Row} {o : Int} {T t n : Nat}

theorem ready (l : since x o T n≤t) (i : Nat) (e : i<n) :
    readyAt x o T i≤t := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [since] at l
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|u
    · omega
    exact ih (by omega) u

theorem interval (n : Nat) : period n=4*2^n := by
  rw [period,Nat.pow_add,Nat.mul_comm]

theorem strict (h : Drifted x o T) {i : Nat} (g : i<n) :
    address x o T i<address x o T n := by
  induction g with
  | refl => exact increasing h _
  | step _ ih => exact Nat.lt_trans ih (increasing h _)

theorem roll (h : Drifted x o T) (l : readyAt x o T n≤t) :
    (∀i<n,read x o T (t+period n) i=read x o T t i) ∧
    read x o T (t+period n) n=(!read x o T t n) := by
  obtain ⟨a,b,_⟩ := settled (taps h n) l
  exact ⟨fun _ g => a _ (strict h g),b⟩

theorem cycle (h : Drifted x o T) (l : since x o T n≤t) :
    ∀i<n,read x o T (t+4*2^n) i=read x o T t i := by
  cases n with
  | zero => intro i g;omega
  | succ n =>
    have e := ready l n (by omega)
    rw [←interval,twice]
    intro i g
    apply stable (taps h n) _ _ _ e
    rcases Nat.eq_or_lt_of_le (show i≤n by omega) with rfl|a
    · exact Nat.le_refl _
    exact Nat.le_of_lt (strict h a)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
