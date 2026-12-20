import Rule30.BobbinLogicTailMirrorCarryDrive

/-! One independent timer samples the population after k free beats.
During these beats the bank has no remaining commands and no further
copies of its low bit. The bit decides whether every beat writes. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Drive
open Drift (Sends flat deposit)
open Latch.Counter (meter ready release armed)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

def timed (r : Bank) (t : List Op) (k : Nat) (u : Tape) :=
  close (elapsed t) start finish (board r t) (deposit (3*k) (meter u))

def sourceWord (r : Bank) (t : List Op) (k : Nat) (u : Tape) :=
  Energy.literal 4 (timed r t k u)

def count (r : Bank) (k : Nat) := r.units+1+k*r.low.toNat

theorem spinning (n : Nat) (b : Bool) (k : Nat) :
    Sends (flat (3*k)) (engine n b) (flat (3*k)) (engine (n+k*b.toNat) b) := by
  induction k generalizing n with
  | zero => simp only [Nat.zero_mul,Nat.add_zero];exact ⟨rfl,rfl⟩
  | succ k ih =>
    have a : Sends (flat 3) (fuel b) (flat 3) (engine b.toNat b) := by
      cases b <;> exact ⟨rfl,rfl⟩
    have c : Sends (flat 3) (engine n b) (flat 3) (engine (n+b.toNat) b) := by
      simpa only [engine,ones_add,List.append_assoc] using (keep (saved .grow) n).join a
    rw [Nat.mul_succ,Nat.add_comm (3*k),Drift.flat.add,Nat.succ_mul k b.toNat,
        Nat.add_comm (k*b.toNat),←Nat.add_assoc]
    exact c.thenRun (ih _)

theorem timedRun (r : Bank) (t : List Op) (k : Nat) (u : Tape) :
    let f := execute r t
    turns ⟨4,timed r t k u⟩ (elapsed t+24+3*k)=⟨4,engine (count f k) f.low++meter u⟩ := by
  have g := closed (complete r t) (arm (execute r t)) (deposit (3*k) (meter u))
  rw [show start.length=24 by rfl] at g
  have h := (spinning ((execute r t).units+1) (execute r t).low k).join
    (Drift.deposit_ok (3*k) (meter u))
  dsimp only
  rw [timed,turns.add,g,Spool.held h.1]
  exact congrArg (State.mk 4) h.2

def flag (b : Bool) : Tape := if b then [1] else []
def dispatch (i : Digit) (b : Bool) (u : Tape) := State.mk (1+i) (flag b++u)

theorem wake (n : Nat) (b : Bool) (u : Tape) :
    turns ⟨4,engine n b++meter u⟩ 3=⟨1,engine (n+b.toNat) b++Latch.Counter.ready u⟩ := by
  cases b with
  | true => exact Latch.Counter.wake n u
  | false =>
    have f : Sends (flat 3) (ones n) (flat 3) (ones n) := keep (saved .grow) n
    have t : Sends (flat 3) (meter u) [4,4,1] (Latch.Counter.ready u) := by
      have a : Sends [4] (meter u) [4] (Release.timer 1 (Latch.Counter.release u)) :=
        Sends.row (Release.peel _)
      have c : Sends [4] (Release.timer 1 (Latch.Counter.release u)) [4] (Latch.Counter.release u) :=
        Sends.row (Release.peel _)
      exact (a.thenRun c).thenRun (Sends.row (armed _))
    have h := f.join t
    simp [engine,fuel]
    have z := Scale.closes (p:=4) (q:=1) (a:=ones n++meter u) (i:=flat 3)
      (by rw [h.1];rfl)
    rw [h.2] at z
    exact z

theorem shift (n : Nat) (b : Bool) :
    send 1 (engine n b)=⟨1,List.replicate n 3++flag b⟩ := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [engine,ones,List.replicate_succ,List.cons_append,List.replicate_succ]
    exact congrArg (pre [3]) ih

theorem reading (n : Nat) (b : Bool) (u : Tape) :
    turns ⟨4,engine n b++meter u⟩ 5=turn (dispatch (phase (n+b.toNat)) b u) := by
  change turns _ (3+2)=_
  rw [turns.add,wake]
  change turn (send 1 (_++_))=_
  rw [send.append,shift]
  change turn (pre _ (send 1 (Latch.writeState 1 _)))=_
  rw [Latch.state]
  change send 1 ((_++_)++u)=_
  rw [List.append_assoc,Release.addAge]
  rfl

theorem increase (r : Bank) (k : Nat) : count r k+r.low.toNat=count r (k+1) := by
  simp [count,Nat.succ_mul,Nat.add_assoc]

theorem branch (r : Bank) (t : List Op) (k : Nat) (u : Tape) :
    let f := execute r t
    (∃i,line source (sourceWord r t k u) i=[]) ↔
      drains (dispatch (phase (count f (k+1))) f.low u) := by
  dsimp only
  rw [Fifo.halt,sourceWord,Energy.install,Depth.drop _ (elapsed t+24+3*k),timedRun,
    Depth.drop _ 5,reading,increase]
  exact (Depth.drop _ 1).symm

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Carry.Drive
