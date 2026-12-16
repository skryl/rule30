import Rule30.QueueDialParityLayout

/-! The literal copies are a distance four apart. After the first two sweeps the entire selected word has been written by the Track table. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare.Focus.Path (live)
open Binary (age parse Move elapsed)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track (machine thin)
open DoubleRelay.Bobbin.Track.Timing (ten warning)
open QueueVeto.FuseTrack (Trial Ready)
open TrackSignal (atRank)
local notation "program" => TrackSignal.table
local notation "tapeAt" => HiddenTile.Ivy.Fifo.line
local notation "input" => Weave.input
set_option maxRecDepth 4200
set_option maxHeartbeats 180000
local notation "payload" => Duplex.P
local notation "image" => Track.emit payload


def expand : Word → Word
  | [] => [false]
  | b::x => false::false::b::false::expand x
def source (x : Word) := expand (layout x)
def first (x : Word) := 31744*x.length-856
def rank (x : Word) := 42624*x.length-290

theorem expandLength (v : Word) : (expand v).length=4*v.length+1 := by
  induction v with
  | nil => rfl
  | cons b v ih => simp only [expand,List.length_cons,ih];omega

theorem firstPass (v : Word) :
    thin ((thin (expand v)).tail)=v ∧ weight (thin (expand v))=weight v := by
  have t (w : Word) : ∃u,thin (expand w)=false::u ∧ thin u=w ∧ weight u=weight w := by
    induction w with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons b w ih =>
      obtain ⟨u,a,d,e⟩ := ih
      refine ⟨b::false::u,?_,?_,?_⟩
      · rw [expand,Track.thin,Track.thin,a]
      · rw [Track.thin,d]
      cases b <;> simp [weight,Track.Timing.ones,List.filter_cons] at * <;> omega
  obtain ⟨u,a,d,e⟩ := t v
  rw [a,List.tail_cons,d]
  exact ⟨rfl,e⟩

theorem enters (v : Word) : (machine payload).state (false,expand v) 2=(false,grow v) := by
  rw [Weave.Machine.state,Weave.Machine.state,Weave.Machine.state,Track.halve,
    expandLength,decide_eq_true (by omega : (4*v.length+1)%2=1),
    Track.substitute,Track.thin_length,expandLength,decide_eq_false (by omega : (4*v.length+1+1)/2%2≠0),
    (firstPass v).1]
  rfl

variable {n : Nat} {x : Word}

theorem sourceLength (h : Fits n x) : (source x).length=1056*x.length-31 := by
  have := big h;rw [source,expandLength,layoutLength h];omega

theorem sweeps (h : Fits n x) :
    Weave.clock (machine payload).compile (false,source x) 2=first x := by
  open Track.Timing in
  rw [exact_clock _ _ 0 (layout x).length Duplex.positive (by rw [source,expandLength];simp),
    commands,Track.Timing.base,Track.Timing.base,Track.Timing.base,Nat.pow_one,thin_pick,
    show ones (thin (source x))=weight (layout x) from (firstPass _).2,
    sourceLength h,layoutWeight h,show Duplex.P.length=5 from rfl]
  have := big h;unfold first;omega

theorem formed (h : Fits n x) (i : Nat) :
    atRank payload (source x) (first x+i)=atRank payload (grow (layout x)) i := by
  change iterateSource CTS.next (Weave.start (machine payload).compile (false,source x)) (first x+i)=_
  rw [←sweeps h,Code.plus,Weave.Machine.reached,source,enters]
  rfl

theorem splitRank (h : Fits n x) : first x+Duplex.rank (grow (layout x))=rank x := by
  rw [first,rank,Duplex.rank,outLength h];have := big h;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
