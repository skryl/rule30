import Rule30.WatchHeadCanalCableClock
import Rule30.WatchHeadCanalCableTide

/-! All header preparation happens at the far end. Use exactly
the Tide interval and clock rates. The receiver and a macroscopic
piece of unmodified carrier are identical on all equal lengths. -/
namespace Rule30.SparseTag.Tide.Fixed
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open Cable (Message Link)

def station (N : Nat) := Sluice.station (height N)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem fits : 30*time xs n≤(station (size xs.length n)).ticks := by
  have := clearance xs n
  unfold station
  omega

def build (e : Nat) := (message xs n e).mount (height (size xs.length n)) (fits xs n)
def link := build xs n (entry xs n b)
def clock := (link xs n b).clock
def start := (link xs n b).physical

theorem loaded : (clock xs n b).Loaded program :=
  (link xs n b).loaded (Focus.agedLoaded (seed program) (Tide.shift xs.length n)
    (Focus.literal program))

theorem blank (e : Nat) (i : Int)
    (h : (station (size xs.length n)).edge+↑(extent (size xs.length n))≤i) :
    (build xs n e).physical i=false := by
  let s := station (size xs.length n)
  have a : address xs.length n+1<3*deadline (size xs.length n)+2 := by
    have := bySize xs n
    unfold address
    omega
  have l := (seed program).decreasing a
  have c : (seed program).tap (3*deadline (size xs.length n)+2)≤radius := by
    have z := (enough xs n).1
    change (seed program).d≤radius at z
    unfold Rotor.Front.Pair.Compass.Queue.Fast.Clock.tap
    omega
  change s.edge+↑(radius-(seed program).tap (3*deadline (size xs.length n)+2)+s.point+
    ↑s.ticks-s.edge).toNat≤i at h
  change Cable.join s (message xs n e).packet i=false
  rw [Cable.join,if_neg (by unfold ForwardLoom.Balance.Station.ray;omega),Cable.translate]
  apply messageEast
  change radius-((basis xs.length n).tap (address xs.length n+1)-
    (1-2*↑(time xs n)))≤i-Cable.anchor s
  rw [basis,Focus.location]
  unfold Cable.anchor
  omega

def paint (e : Nat) : Sluice.Strip :=
  ⟨(build xs n e).physical,(station (size xs.length n)).edge,
    extent (size xs.length n),(build xs n e).base,blank xs n e⟩

def strip (w : Bits) := paint (flags w) (depth w) (launch 0 w)
def code := Sluice.Strip.code strip

theorem encoded : code.row (raw xs n b)=start xs n b := by
  rw [code,Sluice.Strip.encoded,strip,scale,recover]
  dsimp only [paint,start,link,entry]

theorem footprint :
    code.start (raw xs n b)=(station (size xs.length n)).edge ∧
    (code.data (raw xs n b)).length=extent (size xs.length n) := by
  change (strip (raw xs n b)).low=_ ∧ _
  rw [code,Sluice.Strip.width,strip,scale,recover]
  dsimp only [paint]
  exact ⟨Eq.refl _,Eq.refl _⟩

end Rule30.SparseTag.Tide.Fixed
