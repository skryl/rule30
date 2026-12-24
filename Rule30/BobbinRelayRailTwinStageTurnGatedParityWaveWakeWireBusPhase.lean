import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeWireBusConditional

/-!
The odd phase of a rank remains odd in every later complete window.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open Write.Face

/-- A phase in which each frame window of length 2^n has an odd
truth table for the incoming line. -/
def Odd (x : Row) (o : Int) (T n r : Nat) :=
  ∀t≥settledAt x o T n,
    Write.parity (sourceLine x o T (4*t+r) n) (2^n)=true

theorem leading (f : Tape) (n : Nat) :
    Write.parity f (n+1)=(f 0 ^^ Write.parity (fun i => f (i+1)) n) := by
  induction n with
  | zero => simp [Write.parity]
  | succ n ih => rw [Write.parity,ih,Write.parity,Bool.xor_assoc]

theorem rotate (f : Tape) (n : Nat) (w : f n=f 0) :
    Write.parity (fun i => f (i+1)) n=Write.parity f n := by
  have g := leading f n
  rw [Write.parity,w,Bool.xor_comm (Write.parity _ _),Bool.xor_right_inj] at g
  exact g.symm

variable {x : Row} {o : Int} {T t n : Nat}

theorem step (h : Drifted x o T) (l : readyAt x o T n≤t) :
    Write.parity (sourceLine x o T (t+4) n) (2^n)=
    Write.parity (sourceLine x o T t n) (2^n) := by
  have q : sourceLine x o T (t+4) n=(fun i => sourceLine x o T t n (i+1)) := by
    funext i
    unfold sourceLine incoming Write.line Write.samples
    rw [show t+4+delay x o T n+4*i=t+delay x o T n+4*(i+1) by omega]
  rw [q]
  apply rotate
  unfold sourceLine incoming Write.line Write.samples Write.control
  rw [←interval, Nat.mul_zero, Nat.add_zero]
  exact westward h (n:=n) (by omega) _ (by omega)

theorem find (h : Drifted x o T) (n : Nat) : ∃r<4,Odd x o T n r := by
  let u := settledAt x o T n
  have y := ready (readySince (x:=x) (o:=o) (T:=T) (n:=n) (t:=u)
    (Nat.le_refl _)) n (by omega)
  have w := (taps h n).2.2.2
  change Toggle x o (address x o T n) (readyAt x o T n) (period n) at w
  rw [interval] at w
  obtain ⟨r,g,a⟩ := Write.phase w
    (show readyAt x o T n≤4*u+delay x o T n by omega)
  refine ⟨r,g,?_⟩
  intro t l
  change u≤t at l
  induction l with
  | refl =>
    rw [show 4*u+delay x o T n+r=4*u+r+delay x o T n by omega] at a
    exact a
  | @step t v ih =>
    have w : readyAt x o T n≤4*t+r := by
      have z : readyAt x o T n≤t := Nat.le_trans y v
      omega
    rw [show 4*(t+1)+r=4*t+r+4 by omega,step h w,ih]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Wire.Bus
