import Rule30.CouplerCorridorPin
import Rule30.CompassQueueLampMark

/-! Every ordinary Queue lamp has the four-cell eastern guard at
sufficient rank. Compatible injections are unconditional on everything
farther east. The timing and geometry still need to match. -/
namespace Rule30.Coupler.Corridor.Terminal
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Center (word_bit driven)
open Center.Reverse (word crop short)
open Center.Masks (word_next)
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
set_option Elab.async false

variable {x : Row} {a : Int} {m t n : Nat} {b : Bool}

open Pulse (Word)
variable {q : Panel} {j D l : Nat} {w : Word}

def echoAt (j : Nat) (w : Word) (l : Nat) :=
  launch j w + skip j false + 2^(j+2)*l

theorem east (q : Panel) (j : Nat) (h : 3≤j) :
    q.tap (j+1)+4<q.source := by
  have z := q.geometry 0
  have a := q.decreasing (by decide : 0<1)
  have b := q.decreasing (by decide : 1<2)
  have c := q.decreasing (by decide : 2<3)
  have v := q.decreasing (by omega : 3<j+1)
  omega

theorem clearBand (q : Panel) (j : Nat) (w : Word) (l : Nat) :
    q.clear (j+1) (q.stream (echoAt j w l))=true := by
  rw [q.reset,echoAt]
  apply Nat.dvd_add
  · have v := Queue.twice w
    refine ⟨body w/2+2,?_⟩
    rw [formula,skip,if_neg (by decide),Nat.pow_succ,
      show 2^j+2^j*2=2^j*3 by omega,←Nat.mul_add,Nat.mul_assoc]
    congr 1
    omega
  exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _

theorem echoed (q : Panel) (j : Nat) (w : Word) (l : Nat) :
    q.stream (echoAt j w l) (q.tap (j+1))=true ↔ w.head?=some true := by
  rw [echoAt,q.periodic _ _ _ _ (q.decreasing (by omega))]
  exact Lamp.head ..

def Landing (x : Row) (D : Nat) (q : Panel) (j : Nat) (w : Word) (l : Nat) :=
  ∀ i : Nat,i≤4 → run x (length D) (pin D+↑i)=
    q.stream (echoAt j w l) (q.tap (j+1)+↑i)

theorem Landing.guard (h : Landing x D q j w l) (v : 3≤j) : guarded x D := by
  intro i u
  have g := h (i+1) (by omega)
  rw [show pin D+↑(i+1:Nat)=pin D+1+↑i by omega] at g
  rw [g]
  exact ((q.blank ..).mp (clearBand ..)).2 _ (by omega) (by have := east q j v;omega)

theorem Landing.raw (h : Landing x D q j w l) : data x D=true ↔ w.head?=some true := by
  have e := h 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Int.add_zero] at e
  rw [data,e,echoed]

theorem Landing.alarm (h : Landing x D q j w l) (v : 3≤j) (p : 0<D) :
    Column.detects (socket x D) ↔ w.head?≠some true := by
  rw [decision (h.guard v) p,Ne,←h.raw]
  cases data x D <;> decide

theorem Landing.first (h : Landing x D q j w l) (v : 3≤j) (p : 0<D)
    (a : w.head?≠some true) : Column.Heartbeat.breaks (socket x D) (605*D+171) := by
  have z := offered (h.guard v)
  have r : data x D=false := (decision (h.guard v) p).mp ((h.alarm v p).mpr a)
  rw [r] at z
  exact z.first p

theorem Landing.silent (h : Landing x D q j w l) (v : 3≤j) (p : 0<D)
    (a : w.head?=some true) : Column.Heartbeat.intact (socket x D) := by
  have z := offered (h.guard v)
  rw [h.raw.mpr a] at z
  exact (z.quiet p).1

theorem Landing.diagnostic (h : Landing x D q j w l) (v : 3≤j) (p : 0<D) :
    rings (Copy.flip (run (socket x D) (length D)) (pin D)) ↔
    ¬rings (socket x D) := (offered (h.guard v)).veto p

end Rule30.Coupler.Corridor.Terminal
