import Rule30.QueueDialTempoResult

/-! The first letter of every M-site tile survives the even sweeps. Tile concatenation preserves alignment. -/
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


def zeros (n : Nat) : Word := List.replicate n false
def grow (v : Word) := v.flatMap image
def bars (n : Nat) := (List.replicate n [true,false,false,false]).flatten
def weight (v : Word) := Track.Timing.ones v
def odd (v : Word) := decide (weight v%2=1)

theorem flat (x y : Word) : grow (x++y)=grow x++grow y := List.flatMap_append
theorem blank (n : Nat) : grow (zeros n)=zeros n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeros (n+1)=false::zeros n from List.replicate_succ]
    change false::grow (zeros n)=_
    rw [ih]

theorem expansion (x : Word) : (grow x).length=x.length+4*weight x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (image b++grow x).length=_
    rw [List.length_append,ih]
    cases b <;> simp [Track.emit,Duplex.P,weight,Track.Timing.ones,List.filter_cons] <;> omega

theorem bound (x : Word) : weight x≤x.length := List.length_filter_le ..
theorem reflected (x : Word) : weight x+weight (x.map (!·))=x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> simp [weight,Track.Timing.ones,List.filter_cons] at * <;> omega

def Samples (M : Nat) (x u : Word) :=
  (grow x).length=M*u.length ∧ ∀i<u.length,(grow x)[M*i]?=u[i]?

theorem joined {M : Nat} {a b x y : Word} (h : Samples M a x) (k : Samples M b y) :
    Samples M (a++b) (x++y) := by
  rw [Samples,flat,List.length_append,List.length_append,h.1,k.1,Nat.mul_add]
  refine ⟨rfl,?_⟩
  intro i l
  by_cases e : i<x.length
  · by_cases m : M=0
    · have z := h.2 _ e
      rw [List.getElem?_eq_none (by rw [h.1,m];simp),List.getElem?_eq_getElem e] at z
      contradiction
    rw [List.getElem?_append_left (by rw [h.1];exact Nat.mul_lt_mul_of_pos_left e (by omega)),
      List.getElem?_append_left e,h.2 _ e]
  rw [List.getElem?_append_right (by rw [h.1];exact Nat.mul_le_mul_left M (by omega)),
    List.getElem?_append_right (by omega),h.1,←Nat.mul_sub,k.2 _ (by omega)]

theorem blankAt (n i : Nat) (h : i<n) : (zeros n)[i]?=some false := by
  rw [List.getElem?_eq_getElem (by simp [zeros,h])];simp [zeros]

theorem padLength (n : Nat) : (zeros n).length=n := List.length_replicate

theorem silent (M n : Nat) (p : 0<M) : Samples M (zeros (M*n)) (zeros n) := by
  unfold Samples
  rw [blank,padLength,padLength]
  exact ⟨by simp [zeros],fun i l => (blankAt _ _ (Nat.mul_lt_mul_of_pos_left l p)).trans (blankAt n i l).symm⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Parity
