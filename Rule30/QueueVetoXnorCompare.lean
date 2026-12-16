import Rule30.QueueVetoXnorAlarm

/-! The answer compares two different commands on this moving source.
No single fixed initial command suffices across all four inputs. -/
namespace Rule30.QueueVeto.Xnor
open Rule30.DoubleRelay.Bobbin
open Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
open TrackChime
open TrackChime.Vane (P length)
open Weave (Machine)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

theorem record {w : Word} {j r : Nat} {u : Bool} (a : w[j]?=some u) (l : r<8) :
    (Weave.input w)[8*j+r]?=(Weave.letter u)[r]? := by
  induction j generalizing w with
  | zero =>
    cases w with
    | nil => simp at a
    | cons x w =>
      simp at a
      rw [a,Weave.input,List.flatMap_cons,List.getElem?_append_left]
      · simp
      cases u <;> simpa [Weave.letter] using l
  | succ j ih =>
    cases w with
    | nil => simp at a
    | cons x w =>
      rw [List.getElem?_cons_succ] at a
      rw [Weave.input,List.flatMap_cons,List.getElem?_append_right
        (show (Weave.letter x).length≤8*(j+1)+r by
          rw [show (Weave.letter x).length=8 by cases x <;> rfl];omega),
        show (Weave.letter x).length=8 by cases x <;> rfl,show 8*(j+1)+r-8=8*j+r by omega]
      exact ih a

variable {m i j : Nat} {a b : Bool}

theorem raw (l : i<8*total m) :
    (High (Latch.initial P (input m a b)) i ↔
      (Weave.letter (if i/8=972 then a else if i/8=3300 then b else false))[i%8]?=some true) := by
  have h : i<(Latch.initial P (input m a b)).tape.length := by rw [extent];exact l
  have k := count m
  have t : (input m a b)[i/8]?=some (if i/8=972 then a else if i/8=3300 then b else false) := by
    rw [input,pair_at (by decide) (by omega),if_pos (by omega)]
  have p := record t (show i%8<8 by omega)
  rw [Nat.div_add_mod] at p
  rw [High,(Timing.cut _ _ h).2]
  exact iff_of_eq (congrArg (· = some true) p)

theorem single (m i : Nat) (l : i<8*total m) :
    ∃ a b, a≠b ∧ (High (Latch.initial P (input m false false)) i ↔
      High (Latch.initial P (input m a b)) i) := by
  by_cases e : i/8=972
  · exact ⟨false,true,by decide,by rw [raw l,raw l,if_pos e,if_pos e]⟩
  exact ⟨true,false,by decide,by rw [raw l,raw l,if_neg e,if_neg e]⟩

theorem commands (m : Nat) (a b : Bool) :
    (board m a b).bit 7776=(!a) ∧ (board m a b).bit 26400=(!b) := by
  have l := count m
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [(board m a b).read (source m a b),TrackTriplet.valid (source m a b),
      TrackTriplet.high,raw (m:=m) (i:=7776) (by omega)]
    cases a <;> cases b <;> decide
  apply Bool.eq_iff_iff.mpr
  rw [(board m a b).read (source m a b),TrackTriplet.valid (source m a b),
    TrackTriplet.high,raw (m:=m) (i:=26400) (by omega)]
  cases a <;> cases b <;> decide

theorem compared (m : Nat) (a b : Bool) :
    Octet.sample (board m a b).x=decide ((board m a b).bit 7776=(board m a b).bit 26400) := by
  rw [value,(commands m a b).1,(commands m a b).2]
  cases a <;> cases b <;> decide

end Rule30.QueueVeto.Xnor
