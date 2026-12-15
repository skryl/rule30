import Rule30.WatchHeadCanalTideClock

/-! A single encoding. Its finite data interval depends only on
length. Timing reads just the neutral prefix and remaining length.
The active body is fed directly to the moving Queue clock. -/
namespace Rule30.SparseTag.Tide
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (seed)
open ForwardLoom.Scale (detector)
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

def radius : Int := ↑(Rotor.Front.Pair.Compass.Queue.Fast.raw program).length+2
def extent (N : Nat) :=
  let s := Sluice.station (height N)
  (radius-(seed program).tap (3*deadline N+2)+s.point+↑s.ticks-s.edge).toNat

private theorem agedRoom (q : Clock) (r : Int) (h : Focus.origin q r)
    (e : Nat) : Focus.origin (Focus.age q e) r :=
  ⟨h.1,fun i hi => Focus.blank q r h (q.P*e) i hi⟩

private theorem dark (q : Sluice.Inlet) (r : Int) (a : Focus.origin q.ref r)
    (i : Int) (h : r-q.shift≤i) : q.physical i=false := by
  have l : q.ref.tap (q.address+1)≤q.ref.d := by unfold Clock.tap;omega
  have g := a.1
  rw [q.upper i (by unfold Sluice.Inlet.shift at h;omega)]
  exact Focus.blank _ r a _ _ (by omega)

variable (xs : Bits) (n : Nat) (b : Bool)

theorem enough : Focus.origin (basis xs.length n) radius :=
  agedRoom (seed program) radius (Focus.room _) (shift xs.length n)

theorem blankTail (e : Nat) (i : Int)
    (h : (Sluice.station (height (size xs.length n))).edge+↑(extent (size xs.length n))≤i) :
    (prepare xs n e).physical i=false := by
  apply dark (prepare xs n e) radius (enough xs n)
  change radius-((basis xs.length n).tap (address xs.length n+1)-
    (mouth xs n-↑(time xs n)))≤i
  have a : address xs.length n+1<3*deadline (size xs.length n)+2 := by
    have := bySize xs n
    unfold address
    omega
  have l := (seed program).decreasing a
  rw [basis,Focus.location]
  unfold mouth Sluice.port
  dsimp only [extent] at h
  omega

def paint (e : Nat) : Sluice.Strip :=
  ⟨(prepare xs n e).physical,(Sluice.station (height (size xs.length n))).edge,
    extent (size xs.length n),(prepare xs n e).base,blankTail xs n e⟩

def strip (w : Bits) := paint (flags w) (depth w) (launch 0 w)
def code := Sluice.Strip.code strip

theorem encoded : code.row (raw xs n b)=physical xs n b := by
  rw [code,Sluice.Strip.encoded,strip,scale,recover];rfl

theorem footprint :
    code.start (raw xs n b)=(Sluice.station (height (size xs.length n))).edge ∧
    (code.data (raw xs n b)).length=extent (size xs.length n) := by
  change (strip (raw xs n b)).low=_ ∧ _
  rw [code,Sluice.Strip.width,strip,scale,recover]
  dsimp only [paint]
  exact ⟨Eq.refl _,Eq.refl _⟩

theorem detects : detector.eventually (code.row (raw xs n b)) ↔
    Reaches (CTS.initial program (raw xs n b)) := by rw [encoded,result,source]

theorem inseparable {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀n,d∣n+1 → ∀b,L (raw xs n b) ↔ detector.eventually (code.row (raw xs n b))) :
    ¬regular L := by
  apply nonregular xs d hd
  intro n l b
  rw [h n l b,encoded,result]

end Rule30.SparseTag.Tide
