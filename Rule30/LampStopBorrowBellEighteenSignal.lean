import Rule30.LampStopBorrowBellEighteenFlight
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnQuartDuetForkGate

/-!
Five literal inputs separated from a stationary receiver by a blank
interval. Both infinite exteriors are fixed across every separation
and all 32 inputs. No sample is needed to select the delivery time.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen.Signal
open Toggle.Contact.Fork (rim)
open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open Duet.Fork (gate literals)
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

def origin (n : Nat) := rim (18*n)
def pulse (n : Nat) (B G H D L : Bool) : Row := fun i=>
  if origin n≤i ∧ i<origin n+9 then (literals B G H D L).testBit (i-origin n).toNat else false
def install (n : Nat) (B G H D L : Bool) := Flight.mount (pulse n B G H D L) (18*n)
def contact (n : Nat) := 14+36*n
def date (n : Nat) := 35+36*n

variable (n : Nat) (B G H D L : Bool)

theorem start : Duet.Fork.date (18*n)=contact n := by unfold Duet.Fork.date contact;omega
theorem finish : Flight.date (18*n)=date n := by unfold Flight.date date Duet.Fork.date;omega
theorem exact_phase : phase (date n)=1 := by unfold date phase;omega

theorem sign (b : Bool) : Duet.Fork.rotate b (18*n)=b := by
  have p (m : Nat) : Duet.Fork.rotate b (2*m)=b := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ,Duet.Fork.rotate,Duet.Fork.rotate,ih,Bool.not_not]
  rw [show 18*n=2*(9*n) by omega,p]

theorem edge : Center.Edge (pulse n B G H D L) (rim (18*n)) := by
  change Center.Edge _ (origin n)
  refine ⟨?_,fun i l=>if_neg (by omega)⟩
  rw [pulse,if_pos (by omega),Int.sub_self]
  revert B G H D L
  decide +kernel

theorem raw : BlockCut.Has (pulse n B G H D L) (rim (18*n)) 0 (literals B G H D L) 9 := by
  intro i l
  simp only [BlockCut.along,Int.natCast_zero,Int.sub_zero,run]
  change pulse n B G H D L (origin n+↑i)=(literals B G H D L).testBit i
  rw [pulse,if_pos (by omega),show (origin n+↑i-origin n).toNat=i by omega]

theorem launch :
    Duet.Fork.Front (run (pulse n B G H D L) 8) (rim (18*n)-8) (gate B G H D L) :=
  Duet.Fork.generated _ _ _ _ _ (edge _ _ _ _ _ _) (raw _ _ _ _ _ _)

theorem seen (i : Int) (l : origin n≤i) :
    install n B G H D L i=pulse n B G H D L i :=
  Flight.same _ _ _ (by unfold origin rim Duet.Fork.date at *;omega)

theorem inputs : BlockCut.Has (install n B G H D L) (origin n) 0 (literals B G H D L) 9 := by
  intro i l
  simp only [BlockCut.along,Int.natCast_zero,Int.sub_zero,run]
  change install n B G H D L (origin n+↑i)=(literals B G H D L).testBit i
  rw [seen _ _ _ _ _ _ _ (by omega)]
  simpa only [BlockCut.along,Int.natCast_zero,Int.sub_zero,run,origin] using raw n B G H D L i l

theorem free (b g h d l : Bool) (i : Int) (p : i<origin n+2 ∨ origin n+6<i) :
    install n B G H D L i=install n b g h d l i := by
  have a : pulse n B G H D L i=pulse n b g h d l i := by
    unfold pulse
    split
    · have w : ∀B G H D L,∀j : Fin 9,j.val<2 ∨ 6<j.val →
          (literals B G H D L).testBit j.val=(129:Nat).testBit j.val := by decide +kernel
      exact (w B G H D L ⟨(i-origin n).toNat,by omega⟩ (by simp only;omega)).trans
        (w b g h d l ⟨(i-origin n).toNat,by omega⟩ (by simp only;omega)).symm
    rfl
  unfold install Flight.mount
  simp only [a]

theorem written :
    run (install n B G H D L) 8 (origin n)=(!(gate B G H D L)) := by
  rw [install,Flight.visible _ _ _ _ (by unfold origin rim Duet.Fork.date;omega)]
  exact (Duet.Fork.circuit B G H D L (edge _ _ _ _ _ _) (raw _ _ _ _ _ _)).1

theorem landed : Fits (run (install n B G H D L) (date n)) (board (gate B G H D L)) := by
  have q := Flight.land (edge n B G H D L) (launch n B G H D L)
  rwa [finish,sign] at q

theorem alarm (t : Nat) : High (run (install n B G H D L) t) ↔
    (∃m : Nat,t=date n+18*m) ∧ gate B G H D L=true := by
  have q := Flight.high (edge n B G H D L) (launch n B G H D L) t
  rwa [finish,sign] at q

theorem west : Carrier.Alike (install n B G H D L) (exterior 1) (radius (date n)) := by
  have q := uniform (landed n B G H D L)
  rwa [exact_phase] at q

theorem east (i : Int) (l : origin n+9≤i) : install n B G H D L i=false := by
  rw [seen _ _ _ _ _ _ _ (by omega),pulse,if_neg (by omega)]

end Rule30.LampStop.Borrow.Bell.Eighteen.Signal
