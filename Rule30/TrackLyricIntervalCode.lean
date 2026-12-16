import Rule30.TrackLyricIntervalSource
import Rule30.PentaTollEastStrikeGridFifoCyclicLaw

/-! A fixed injective expansion of the original letters in groups of four.
Two inert slots are inserted and the third letter is optionally inverted.
All original letters are retained. The alternating command gate therefore
sees the selector at positions 4i+2 without searching the word. -/
namespace Rule30.TrackLyric.Interval
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track
open Penta.Toll.East.StrikeGrid.Fifo
set_option Elab.async false
set_option maxHeartbeats 1150000

def pad (inv : Bool) : Word → Word
  | a::b::c::d::w => false::a::false::b::(inv ^^ c)::d::pad inv w
  | w => false::w

def unpack (inv : Bool) : Word → Word
  | _::a::_::b::c::d::w => a::b::(inv ^^ c)::d::unpack inv w
  | w => w.tail

theorem lossless (inv : Bool) (w : Word) : unpack inv (pad inv w)=w := by
  induction w using pad.induct with
  | case1 a b c d w ih =>
    rw [pad,unpack,ih]
    cases inv <;> cases c <;> rfl
  | case2 w g =>
    cases w with
    | nil => rfl
    | cons a w =>
      cases w with
      | nil => rfl
      | cons b w =>
        cases w with
        | nil => rfl
        | cons c w =>
          cases w with
          | nil => rfl
          | cons d w => exact False.elim (g _ _ _ _ _ rfl)

theorem pairCount (a b : Bool) (w : Word) (k : Nat) :
    Cyclic.count (a::b::w) (k+2)=Cyclic.count w k+a.toNat := by
  induction k with
  | zero => cases a <;> cases b <;> rfl
  | succ k ih =>
    rw [show k+1+2=k+2+1 by omega,Cyclic.count,ih,Cyclic.count]
    simp only [List.getElem?_cons_succ,Cyclic.active,Nat.add_mod_right]
    omega

theorem fullPair (a b : Bool) (w : Word) :
    Cyclic.count (a::b::w) (a::b::w).length=Cyclic.count w w.length+a.toNat :=
  pairCount a b w w.length

theorem selection (a b c d : Bool) (w : Word) :
    selected (a::b::c::d::w)=c::selected w := by
  change pick 4 2 ([a,b,c,d]++w)=_
  rw [pick_append (by decide) (by decide),show pick 4 2 [a,b,c,d]=[c] by
    cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel]
  rw [show (2+4-[a,b,c,d].length%4)%4=2 by simp]
  rfl

theorem layout (inv : Bool) (w : Word) (h : w.length%4=1) :
    (pad inv w).length=6*(w.length/4)+2 ∧
      Cyclic.count (pad inv w) (pad inv w).length=(selected w).count (!inv) := by
  induction w using pad.induct with
  | case1 a b c d w ih =>
    simp only [List.length_cons] at h
    obtain ⟨l,e⟩ := ih (by omega)
    rw [pad,selection]
    constructor
    · simp only [List.length_cons,l];omega
    rw [fullPair,fullPair,fullPair,e]
    cases c <;> cases inv <;> simp [List.count_cons]
  | case2 w g =>
    cases w with
    | nil => simp at h
    | cons a w =>
      cases w with
      | nil => cases inv <;> cases a <;> decide
      | cons b w =>
        cases w with
        | nil => simp at h
        | cons c w =>
          cases w with
          | nil => simp at h
          | cons d w => exact False.elim (g _ _ _ _ _ rfl)

theorem missing (a b c : Nat) : (band a b c).count false=b := by
  unfold band ones DoubleRelay.Bobbin.Track.Z
  simp [List.count_replicate]

end Rule30.TrackLyric.Interval
