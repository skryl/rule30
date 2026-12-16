import Rule30.TrackSingletonRead

/-! One sender per input. The start date depends only on the
encoded input and the clock, never on a selected future visit. -/
namespace Rule30.TrackSingleton
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false

variable (q : Clock) (P w : Word) (k : Nat)

def epoch (q : Clock) (w : Word) := age q 0 (Weave.input w)
def date := age q k (queue P w k)
def elapsed := date q P w k-epoch q w
def sender (q : Clock) (w : Word) := Queue.Flare.Focus.age q (epoch q w)
def tick := q.P*elapsed q P w k
def lamp (x : Row) :=
  run x (tick q P w k) (q.tap (rank k)+↑(tick q P w k))=false

theorem advance : date q P w k<date q P w (k+1) := by
  unfold date
  cases e : queue P w k with
  | nil =>
    have f : queue P w (k+1)=[] := by
      rw [TrackBeacon.queue,HiddenTile.Ivy.Fifo.tick,←TrackBeacon.queue,e];rfl
    rw [f,age,age,Nat.mul_succ 3 k,Nat.pow_add,show 2^3=8 by decide,Nat.mul_assoc,
      show Queue.body []=0 by rfl]
    apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
    have a := limits q k 0 (tip [])
    have b := limits q (k+1) 0 (tip [])
    rw [List.length_nil]
    omega
  | cons b u =>
    rw [TrackBeacon.step e,←travel]
    exact Nat.lt_add_of_pos_right (positive ..)

theorem absolute : epoch q w+elapsed q P w k=date q P w k := by
  apply Nat.add_sub_of_le
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (advance ..))

theorem actual :
    (sender q w).row (elapsed q P w k)=q.row (date q P w k) := by
  rw [sender,Queue.Flare.Focus.aged,absolute]

private theorem framed (c : Clock) (p t T : Nat) (e : c.P=p) (i : Int) (x : Row) (b : Bool)
    (h : c.row t=x) (z : T=p*t) (d : b=x i) :
    run c.x T (i+↑T)=false ↔ b=false := by
  rw [z,d,←e,←h];exact Iff.rfl

theorem period (e : Nat) : (Queue.Flare.Focus.age q e).P=q.P := rfl

theorem senderPeriod : (sender q w).P=q.P := period q (epoch q w)
theorem tickCount : tick q P w k=q.P*elapsed q P w k := rfl
theorem value : contact q k (queue P w k)=(q.row (date q P w k)) (q.tap (rank k)) := by
  rw [date,contact]
theorem scene (x : Row) : lamp q P w k x ↔ run x (tick q P w k) (q.tap (rank k)+↑(tick q P w k))=false := Iff.rfl
theorem physical :
    lamp q P w k (sender q w).x ↔ contact q k (queue P w k)=false := by
  apply Iff.trans (scene ..)
  exact framed (sender q w) q.P (elapsed q P w k) (tick q P w k) (senderPeriod ..) (q.tap (rank k))
    (q.row (date q P w k)) (contact q k (queue P w k)) (actual q P w k) (tickCount ..) (value ..)

theorem complete (j : Nat) (v : Word) :
    reads q ((sender q w).row (elapsed q P w k)) j v=true ↔ j=k ∧ v=queue P w k := by
  rw [actual]
  exact parsed ..

theorem visit (c : Clock) (e : c.E=epoch q w) :
    c.E+elapsed q P w k=age q k (queue P w k) := by
  rw [e,absolute];rfl

theorem prior (c : Clock) (g : c.E=epoch q w)
    (h : c.Loaded (Shape.table P)) (e : queue P w k≠[]) :
    let x := c.row (elapsed q P w k)
    let s := wait q k c (Queue.Fast.shape (Shape.table P)) (queue P w k).length x
    0<s ∧ elapsed q P w k+s=elapsed q P w (k+1) := by
  dsimp only
  have b := transition q k c h e _ (visit q P w k c g)
  refine ⟨b.1,?_⟩
  apply Nat.add_left_cancel (n:=epoch q w)
  rw [←Nat.add_assoc,absolute,absolute]
  exact b.2

theorem readOn (c : Clock) (e : c.E=epoch q w) (j : Nat) (v : Word) :
    c.check (c.row (elapsed q P w k)) (age q j v) (width j v)=true ↔
      j=k ∧ v=queue P w k := by
  rw [c.test,visit q P w k c e,←q.residue]
  exact parsed ..

end Rule30.TrackSingleton
