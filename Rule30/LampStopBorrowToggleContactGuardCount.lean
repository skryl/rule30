import Rule30.LampStopBorrowToggleContactGuard
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardScale

/-!
One timing unit per count is long enough for a complete stationary
branch and any selected later serial digit. At its end the generated
positive count still has its original pitch and a compatible Pending
port, now one unit shorter. No replacement is needed in the ordinary run.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Residual
open LampStop.Borrow.Toggle
open Zero (Pending)
open Bank (Boot)
open Parity.Borrow (close)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def pitch (n : Nat) := 10+12*n
def age (n : Nat) := 816+1152*n
def time (T : Nat) (w : ListOf) (n : Nat) := date (epoch T (pitch n) (close w).length)
def build (x y : Row) (T : Nat) (w : ListOf) (n : Nat) := scaled x y T (close w) (pitch n)
def carry (z : Row) (n c : Nat) := Pending z (200+↑(age n)) (96*(pitch n*c)) true

variable {x : Row} {b : Bool} {T L n w a : Nat} {v : ListOf}

theorem land (h : Boot x T L b) (d : 0≤count v b) (y : Row) (n : Nat) :
    Contact.Landed (build x y T v n) y (decide (count v b=0)) (time T v n) := by
  have z := reached (m:=pitch n) (w:=close v) h (by rw [(Parity.Borrow.closed v b).1];exact d)
    y (by unfold pitch;omega)
  rw [testClose] at z
  exact z

theorem down (h : Boot x T L b) (d : 0<count v b) (y : Row) (n : Nat) :
    carry (Rule30.run (build x y T v n) (time T v n+age n)) n ((count v b).toNat-1) := by
  obtain ⟨g,u⟩ := across h (pitch n) (close v) (by rw [(Parity.Borrow.closed v b).1];omega)
  rw [(Parity.Borrow.closed v b).1,(Parity.Borrow.closed v b).2] at u
  have p : wait (pitch n*(count v b).toNat) false=
      144+age n+96*(pitch n*((count v b).toNat-1)) := by
    have f := Nat.mul_add (pitch n) ((count v b).toNat-1) 1
    rw [Nat.sub_add_cancel (by omega : 1≤(count v b).toNat),Nat.mul_one] at f
    rw [wait,f,show false.toNat=0 by rfl]
    unfold pitch age
    omega
  have q := waiting (Zero.pending u) g y (by unfold age;omega : 12∣age n) (by omega)
  rw [p,Nat.add_sub_cancel_left] at q
  exact q

theorem edited (h : Boot x T L b) (d : 0<count v b) (y : Row) (n : Nat)
    (r : Nat) (l : r≤age n) (i : Int) (e : i<176+↑r) (z : Bool) :
    carry (Rule30.run (HiddenTile.Relay.put (Rule30.run (build x y T v n) (time T v n+r)) i z)
      (age n-r)) n ((count v b).toNat-1) := by
  have q := down h d y n
  rw [run_add] at q
  rw [run_add (build x y T v n)]
  exact intact q l i e z

theorem generated (h : Boot x T L b) (d : 0≤count v b) (l : n<w) (u : a<2^w) :
    let z := build x (Contact.compare true w a a) T v n
    let r := time T v n
    (Rule30.run z (r+(age n-1)) (-10)=true ↔ count v b=0) ∧
    (∀t,Probe.detector.fires (Rule30.run z t) ↔ t=r+97+1152*w+96 ∧ count v b=0) ∧
    (∀e t,Probe.detector.fires (Rule30.run (Contact.intervene z r n e) t) ↔
      1152*n+718+t=1152*w+96 ∧ e=true) ∧
    (0<count v b →
      carry (Rule30.run z (r+age n)) n ((count v b).toNat-1) ∧
      ∀e,carry (Rule30.run (Contact.intervene z r n e) 1) n ((count v b).toNat-1)) := by
  let y := Contact.compare true w a a
  have g := land h d y n
  obtain ⟨_,c,q⟩ := g.retains l u
  refine ⟨?_,?_,q,?_⟩
  · dsimp only
    rw [show time T v n+(age n-1)=time T v n+97+(1152*n+718) by unfold age;omega,
      c,decide_eq_true_eq]
  · intro t
    rw [g.test u u]
    apply and_congr Iff.rfl
    unfold Write.Arithmetic.flag
    by_cases s : count v b=0 <;> simp [s]
  intro e
  refine ⟨down h e y n,fun z => ?_⟩
  have k := edited h e y n (age n-1) (by omega) (-10) (by omega) z
  rw [show age n-(age n-1)=1 by unfold age;omega,
    show time T v n+(age n-1)=time T v n+97+(1152*n+718) by unfold age;omega] at k
  exact k

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Residual
