import Rule30.DoubleRelayBobbinTrackSoloFencePilot

/-! The provisional pilot supplies every dyadic clock witness and puts the chosen command strictly beyond the previous history. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false

namespace Stage
variable {s : Job} (p : Stage s)

def bound (T : Nat) :=
  Odometer.first (TrackChime.Cycle.delta p.pilot 38 T) (36+p.beginAt+T)

theorem change (j : Nat) :
    let T := s.period*2^j
    Ruler.frame p.pilot T (38-↑(p.bound T))≠p.pilot (38-↑(p.bound T)) := by
  intro T a
  have b : TrackChime.Cycle.delta p.pilot 38 T (p.bound T)=false := by
    rw [TrackChime.Cycle.delta,a,Bool.xor_self]
  obtain ⟨_,earlier,last⟩ := Odometer.first_spec (TrackChime.Cycle.delta p.pilot 38 T)
    (36+p.beginAt+T)
  have q : p.bound T=36+p.beginAt+T := last b
  apply p.opens (s.dyadic j)
  intro i h
  by_cases g : 38≤i
  · exact TrackChime.Cycle.returns _ p.returns (2^j) i g
  have k : TrackChime.Cycle.delta p.pilot 38 T (38-i).toNat=false := by
    by_cases a : (38-i).toNat<p.bound T
    · exact earlier _ a
    change (11:Int)-↑p.beginAt-↑T-9≤i at h
    rw [show (38-i).toNat=p.bound T by omega]
    exact b
  rw [TrackChime.Cycle.delta,show (38:Int)-↑(38-i).toNat=i by omega] at k
  exact (show ∀a b : Bool,(a ^^ b)=false → a=b by decide) _ _ k

def clock : Clock where
  x := p.pilot
  d := 38
  P := s.period
  E := 0
  B j := p.bound (s.period*2^j)
  H := p.returns
  L := p.change

def index := p.beginAt+100+s.payload.length
def rank := s.rank p.index
def tick := Reader.tick p.clock s.source s.payload p.rank
def ray := p.clock.tap (3*p.rank+1)
def depth := (11-p.ray).toNat
def hops := p.tick-p.depth
def receipt := p.tick+p.hops

theorem extent : p.beginAt+100+s.payload.length≤p.rank := s.high p.index

theorem margin : p.beginAt+20≤p.depth ∧ (11:Int)-↑p.depth=p.ray := by
  have h := p.extent
  have a : p.ray+↑(3*p.rank+1:Nat)≤38 := Resume.depth p.clock _
  unfold depth
  omega

theorem room : 1<p.hops ∧ p.depth+p.hops=p.tick := by
  have a : _≤p.tick := (Reader.interval p.clock s.live p.rank).1
  have b := Resume.size p.clock p.rank
  have g := Resume.gap_le p.clock p.rank
  have d := p.margin.2
  unfold ray Clock.tap at d
  rw [show p.clock.d=38 from rfl] at d
  unfold Resume.gap at g
  unfold hops
  omega

theorem marker : Reader.pin p.clock s.source s.payload p.rank=11+↑p.hops := by
  change p.ray+↑p.tick=_
  have a := p.margin.2
  have b := p.room.2
  omega

theorem head :
    run p.pilot p.tick (11+↑p.hops)=heads s.source s.payload p.rank := by
  rw [←p.marker]
  exact Reader.read p.clock s.live p.rank

end Stage

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence
