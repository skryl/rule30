import Rule30.CompassQueueStationGate
import Rule30.DoubleRelayBobbinTrackQuietAnchorLatch

/-! The appointment fixes a finite upper cut. All earlier probes
and all commands through that cut survive the installation on the
same row as the fixed-site 01 detector. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Watched (alarm)
open Watched.Control.Motion.Vault (Ray.walk)
open Rotor.Front.Pair.Compass.Queue.Station
set_option Elab.async false

def cutAt (k : Nat) := clock.tap (k+2)
def data (w : Word) (k : Nat) :=
  Plan.Packed.pack (fun i => board w (cutAt k+↑i)) (1-cutAt k).toNat

def install (w : Word) (k n : Nat) := armed n (data w k)
def shiftBy (k n : Nat) := start n-cutAt k
def view (w : Word) (k n : Nat) : Row := fun i => install w k n (i+shiftBy k n)

variable (w : Word) (k n : Nat)

theorem decode (i : Nat) : (data w k).testBit i = board w (cutAt k+↑i) := by
  rw [data,Plan.Packed.pack_bit]
  by_cases a : i<(1-cutAt k).toNat
  · rw [decide_eq_true a,Bool.true_and]
  rw [decide_eq_false a,Bool.false_and,blank w _ (.inr (by omega))]

theorem translate (t : Nat) (i : Int) :
    run (view w k n) t i=run (install w k n) t (i+shiftBy k n) := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    rw [run,run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem upper : ∀ i≥cutAt k, view w k n i=board w i := by
  intro i l
  obtain ⟨j,rfl⟩ : ∃j : Nat,i=cutAt k+↑j := ⟨(i-cutAt k).toNat,by omega⟩
  rw [view,install,shiftBy,show cutAt k+↑j+(start n-cutAt k)=start n+↑j+↑(0:Nat) by omega]
  exact (cut n (data w k) 0 j).trans (decode w k j)

theorem retained (t : Nat) (i : Int) (l : cutAt k≤i) :
    run (install w k n) t (i+↑t+shiftBy k n) = run (board w) t (i+↑t) :=
  (translate w k n t _).symm.trans (Ruler.same (upper w k n) t i l)

theorem taps (t i : Nat) (l : i≤k+1) :
    ray (view w k n) i t=ray (board w) i t := by
  apply Ruler.same (upper w k n)
  rcases Nat.eq_or_lt_of_le l with rfl|b
  · exact Int.le_refl _
  exact Int.le_of_lt (clock.decreasing (by omega))

theorem contact :
    run (install w k n) n (start n+↑n)=ray (board w) (k+1) n := by
  rw [show start n+↑n=cutAt k+↑n+shiftBy k n by unfold shiftBy;omega]
  exact retained w k n n _ (Int.le_refl _)

variable (p : CTS.Program)

theorem same {i : Nat} (l : i≤k+2) :
    hands p w.length (view w k n) i=hands p w.length (board w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [hands,hands,ih (by omega)]
    exact congrArg (advance _ _ _) (taps w k n _ i (by omega))

theorem command {i : Nat} (l : i≤k+1) (r : Nat) :
    let x := view w k n
    let y := board w
    let t := Anchor.command p w.length x i r
    t=Anchor.command p w.length y i r ∧
      run (install w k n) t (clock.tap (i+1)+↑t+shiftBy k n)=bit p w.length y i := by
  dsimp only
  rw [←translate,Anchor.command,Anchor.command,same w k n p (by omega : i≤k+2)]
  exact ⟨rfl,(taps w k n _ i l).trans (reads _ _ _ _)⟩

theorem spans {j : Nat} (l : arrival p w j≤k) :
    index p w.length (view w k n) j=arrival p w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have b := Nat.le_trans (step p w j) l
    rw [index,ih b,same w k n p (by omega : arrival p w j≤k+2)]
    rfl

theorem preserved {j : Nat} (l : arrival p w (2*j)≤k) (r : Nat) :
    let x := view w k n
    let y := board w
    visit p w.length x j=visit p w.length y j ∧
    date p w.length x j r=date p w.length y j r ∧
    pulse p w.length x j r=pulse p w.length y j r := by
  have a : visit p w.length (view w k n) j=arrival p w (2*j) := spans w k n p l
  have b : date p w.length (view w k n) j r=date p w.length (board w) j r := by
    rw [date,a,same w k n p (by omega : arrival p w (2*j)≤k+2)];rfl
  refine ⟨a,b,?_⟩
  dsimp only
  rw [pulse,pulse,b,a]
  exact taps w k n _ _ (Nat.add_le_add_right l 1)

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Station
