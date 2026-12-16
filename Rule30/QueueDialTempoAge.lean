import Rule30.QueueDialDuplexResult

/-! A positive retiming for arbitrary binary cyclic tag tables. Extra delay depends on just the head and a 48-letter threshold, and leaves the raw voltage and its echoes unchanged. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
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
open Duplex (Good P block rank)


def premium := 4509105842814978
def extra (k z : Nat) : Nat :=
  if k=0 then 0 else if z%2=0 then 2*premium else premium+if 281474976710655≤z then 1 else 0
def charge (k : Nat) (w : Word) := extra k (Binary.body w)
def stamp (k : Nat) (w : Word) := 2^k*(2*Binary.body w+5+4*charge k w)

theorem threshold (w : Word) : 281474976710655≤Binary.body w ↔ 48≤w.length := by
  have a := Binary.bounds w
  have v : 2^48=281474976710656 := by decide
  constructor
  · intro g
    apply Nat.le_of_not_gt
    intro f
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length+1≤48)
    omega
  intro g
  have := Nat.pow_le_pow_right (by decide : 0<2) g
  omega

theorem simple (k : Nat) (w : Word) :
    charge k w=(if k=0 then 0 else if w.headD true then 2*premium else
      premium+if 48≤w.length then 1 else 0) := by
  have e : Binary.body w%2=0 ↔ w.headD true=true := by
    cases w with
    | nil => decide
    | cons b v => cases b <;> simp [Binary.body] <;> omega
  simp only [charge,extra,e,threshold]

theorem limit (k : Nat) (w : Word) : charge k w≤2*premium := by
  rw [simple,premium];repeat' first | split | omega

theorem sufficient (k : Nat) (w : Word) : premium≤charge (k+1) w := by
  rw [simple,premium];repeat' first | split | omega

theorem start (w : Word) : stamp 0 w=age 0 w := by simp [stamp,charge,extra,age]

theorem delayed (k : Nat) (w : Word) : stamp k w=age k w+2^(k+2)*charge k w := by
  rw [stamp,age,Nat.mul_add,Nat.pow_add,show 2^2=4 by decide,Nat.mul_assoc _ 4]

theorem faithful (k x y : Nat)
    (e : 2*x+5+4*extra k x=2*y+5+4*extra k y) : x=y := by
  unfold extra at e
  repeat' first | split at e | omega

theorem code (n : Nat) : ∃v,Binary.body v=n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · exact ⟨[],h.symm⟩
    obtain ⟨v,y⟩ := ih ((n-1)/2) (by omega)
    by_cases e : n%2=0
    · exact ⟨true::v,by rw [Binary.body,y,Bool.toNat_true];omega⟩
    exact ⟨false::v,by rw [Binary.body,y,Bool.toNat_false];omega⟩

theorem represents (k : Nat) (w : Word) : ∃v,stamp k w=age k v ∧ v.headD true=w.headD true := by
  obtain ⟨v,b⟩ := code (Binary.body w+2*charge k w)
  refine ⟨v,?_,?_⟩
  · rw [stamp,age,b];congr 1;omega
  have d (u : Word) : (u.headD true).toNat+Binary.body u%2=1 := by
    cases u with
    | nil => rfl
    | cons x u => cases x <;> simp [Binary.body] <;> omega
  have q := d v
  have y := d w
  generalize v.headD true=a at *
  generalize w.headD true=c at *
  cases a <;> cases c <;> simp [Bool.toNat] at * <;> omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tempo
