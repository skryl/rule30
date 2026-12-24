import Rule30.TrackSpoolSpindlePortalShadeLatchRotorMemoryNandLoop
import Rule30.GridRevisitClockRailCounterRestartScript

/-!
A live counter supplies the first operand without a transfer. Its
nonzero bit selects a fresh quota through the one-pin NAND. The
two distances are part of the command. The old magnitude is spent.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 13000
set_option maxHeartbeats 26000000

namespace Shade.Latch.Rotor.Memory.Nand
open Five.Break (Gate)
open Grid.Revisit.ClockRail.Machine

namespace Count

structure Choice where
  enable : Bool
  high : Nat
  low : Nat
  deriving DecidableEq

def Choice.select (q : Choice) (a : Bool) := !(a && q.enable)
def Choice.amount (q : Choice) (a : Bool) := if q.select a then q.high else q.low
def Choice.result (q : Choice) (a : Bool) := (0 != q.amount a)
def Choice.ticks (q : Choice) := 195+495*q.high+495*q.low
def Choice.width (q : Choice) := 327+713*q.high+713*q.low

/-- Eleven ticks bring the transfer and marker launch to 195 ticks,
an exact multiple of the 15-tick charging clock. -/
def waitGate (b : Bool) : Gate := ⟨b.toNat,1,22,0,1,b.toNat,digits "00000000000"⟩
def pad := (waitGate false).load
def burst (p : Bool) : Nat → Tape → Tape
  | 0,s => s
  | k+1,s => Restart.room p (burst p k s)
def Choice.load (q : Choice) (s : Tape) :=
  slot q.enable (pad (Renew.adapter .keep (burst false q.high (burst true q.low s))))

theorem waitOk (b : Bool) : (waitGate b).Valid := by
  unfold Five.Break.Gate.Valid
  decide +revert +kernel

variable {x s : Tape} {n i : Nat} {b p : Bool} {q : Choice}

theorem glide (l : 2≤n) (d : drop x (n+1)=pad s) :
    steps x 11 (n+22)=x n ∧ drop (steps x 11) (n+22+1)=s := by
  have w : Window x n 1 (x n).toNat.testBit := by
    intro j hj
    rw [show j=0 by omega,Nat.add_zero]
    cases x n <;> rfl
  obtain ⟨h,u⟩ := Five.Break.Gate.run (s:=s) (waitOk (x n)) l w d
  exact ⟨(h 0 (by change 0<1;decide)).trans (by change (x n).toNat.testBit 0=x n;cases x n <;> rfl),u⟩

theorem launch (l : 2≤n) (d : drop x (n+1)=q.load s) :
    Restart.At (steps x 195) (n+327+1) (0,q.select (x n))
      (burst false q.high (burst true q.low s)) := by
  unfold Choice.load at d
  obtain ⟨a,e⟩ := pulseAt l d
  obtain ⟨b,h⟩ := glide (by omega) e
  obtain ⟨g,r⟩ := Renew.release (by omega) h
  rw [b,a] at g
  rw [show 195=180+11+4 by rfl,steps_add,steps_add _ _ 11]
  exact ⟨by omega,g,r⟩

theorem charge {k : Nat} (d : Restart.At x n (i,b) (burst p k s)) :
    Restart.At (steps x (495*k)) (n+713*k) (i+(p != b).toNat*k,b) s := by
  induction k generalizing x n i with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,steps] using d
  | succ k ih =>
    have u : Restart.At (steps x 495) (n+713) (i+(p != b).toNat,b) (burst p k s) :=
      ⟨by have := d.1;omega,Restart.charge d.1 d.2.1 d.2.2⟩
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.add_comm _ 495,Nat.add_comm _ 713,
      steps_add,←Nat.add_assoc n,Nat.add_comm ((p != b).toNat*k),←Nat.add_assoc i]
    exact ih u

theorem writeCount (l : 2≤n) (d : drop x (n+1)=q.load s) :
    Restart.At (steps x q.ticks) (n+q.width+1) (q.amount (x n),q.select (x n)) s := by
  have t := charge (charge (launch l d))
  have a (v : Bool) : 0+(false != v).toNat*q.high+(true != v).toNat*q.low =
      if v then q.high else q.low := by cases v <;> simp
  rw [a] at t
  rw [Choice.ticks,steps_add,steps_add _ _ (495*q.high),
    show n+q.width+1=n+327+1+713*q.high+713*q.low by unfold Choice.width;omega]
  exact t

theorem digit (h : Restart.At x (n+1) (i,b) s) {r : Nat} (l : r≤i) :
    steps x (15*r) n=(r != i) := by
  rw [←run_eq]
  exact forward_sample (AndWave.exactFront h.2.1) l

theorem nonzero (h : Restart.At x (n+1) (i,b) s) : x n=(0 != i) :=
  digit h (Nat.zero_le _)

/-- Both the actual arithmetic result and its next Boolean input. -/
theorem nextCount (l : 2≤n) (h : Restart.At x (n+1) (i,b) (q.load s)) :
    Restart.At (steps x q.ticks) (n+q.width+1) (q.amount (0 != i),q.select (0 != i)) s ∧
    steps x q.ticks (n+q.width)=q.result (0 != i) := by
  have t := writeCount l h.2.2
  rw [nonzero h] at t
  exact ⟨t,nonzero t⟩

theorem step (l : 2≤n) (h : drop x (n+1)=q.load s) :
    steps x q.ticks (n+q.width)=q.result (x n) ∧ drop (steps x q.ticks) (n+q.width+1)=s :=
  ⟨nonzero (writeCount l h),(writeCount l h).2.2⟩

end Count

end Shade.Latch.Rotor.Memory.Nand
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
