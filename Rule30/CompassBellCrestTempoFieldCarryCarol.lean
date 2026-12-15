import Rule30.ForwardLoomBeaconResult
import Rule30.WatchHeadCanalChimeResult
import Rule30.CompassBellCrestTempoFieldCarryClaveSiren

/-! A delayed Chime writer on the Canal background. Use Beacon's phase recovery at any slot. The zero slot is the undisturbed background. -/
namespace Rule30.ForwardLoom.Carol
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Tower.Sentry
open Canal (Lower lay)
open Canal.Compare (origin base intact)
open Beacon (epoch site cut depth locate)
open Watched.Control.Seven.Edge.Sound.Port (West)

open Quick.Seven.Library.Steer.Back (repair restore)
open Beacon (emptyRow)

def rank (n : Nat) := 13*depth n
def sender (n : Nat) := Canal.Chime.board (rank n) true
def patch (n : Nat) : Row := repair emptyRow (epoch n) (site n+41) (sender n)

theorem aligned (n : Nat) : Canal.site (rank n)=site n := by
  unfold Canal.site rank site origin
  omega

theorem profile (n : Nat) : sender n=lay (site n) 0 (Canal.Chime.seed true) := by
  rw [sender,Canal.Chime.board,aligned]

theorem periodic (n : Nat) : Lower base (site n) 0 := intact _

theorem installed (n : Nat) : run (patch n) (epoch n)=sender n := by
  have a : ∀t,run emptyRow t=emptyRow := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  apply (restore (x:=emptyRow) (r:=site n+41) (t:=epoch n) (y:=sender n) _).1
  intro i hi
  rw [a,profile]
  obtain ⟨k,rfl⟩ : ∃k : Nat,i=site n+1+↑k := ⟨(i-site n-1).toNat,by omega⟩
  rw [Canal.upper,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (by decide : Canal.Chime.seed true<2^41) (Nat.pow_le_pow_right (by decide) (by omega : 41≤k)))]
  rfl

theorem stock (n : Nat) : West base (patch n) (cut n) := by
  have a : Lower (run (patch n) (epoch n)) (site n-533) 0 := by
    rw [installed,profile]
    have p := Beacon.retreat (Canal.lower (site n) 0 (Canal.Chime.seed true)) 13
    rw [show site n-41*↑(13:Nat)=site n-533 by omega] at p
    exact p.phase (by decide)
  have r := (Canal.Latch.west (Beacon.retreat a 8)).west.west.west.west.west
  have e := (Beacon.distance n).1
  rw [show site n-533-41*↑(8:Nat)-41*↑(epoch n)-41-41-41-41-41=cut n by unfold epoch;omega] at r
  intro j hj
  obtain ⟨k,rfl⟩ : ∃k : Nat,j=cut n-↑k := ⟨(cut n-j).toNat,by omega⟩
  exact (intact (Beacon.index n) k).trans ((r.phase (u:=0) (by decide)) k).symm

end Rule30.ForwardLoom.Carol
