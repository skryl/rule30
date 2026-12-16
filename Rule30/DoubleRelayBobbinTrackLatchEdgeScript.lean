import Rule30.DoubleRelayBobbinTrackLatchEdgeSimulation
import Rule30.DoubleRelayBobbinTrackLatchEdgeEmitter
import Rule30.DoubleRelayBobbinTrackLatchDuoResult

/-! A fixed eight-rule table with an input-independent pair of
stationary listening phases, on the literal or prepared Walker clock. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {α : Type} (a : Alphabet α) (c : Controller α)

theorem cost : (P a c).length+1=(enlarge a).size c := by
  have g := congrArg List.length (P_last a c)
  rw [List.length_append,tag_length] at g
  exact g

theorem input_length (w : List α) :
    (input a c w).length=(Latch.input a c w).length+(enlarge a).size c := by
  rw [input,frameWord,List.length_append,core_length a c _ .even (.inl rfl),train_front,
    List.length_append,tag_length,show (train a c 0).length=0 from rfl,Nat.add_zero]
  rfl

theorem certify (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {w : List α} (hw : w≠[])
    (safe : ∀n,iterateSource (Track.step c) w n≠[] → Ready c (iterateSource (Track.step c) w n))
    {H : Prop} (e : Halts (Track.step c) (·=[]) w ↔ H) :
    Emitter (P a c) (input a c w) H ∧ (¬H → Last (P a c) (input a c w)) :=
  ⟨emitter (simulation a c ne) safe (start a c hw) (input_live a c w) e,
    fun no => safeLast (safety a c ne) safe (start a c hw) (fun h => no (e.mp h))⟩

theorem program_length (h : (enlarge a).size c=12885098496) : (P a c).length=12885098495 :=
  Nat.add_right_cancel (m:=1) (Eq.trans (cost a c) h)

theorem tune {u : Word} (h : u.length=12885098495) : Duo.Tuned u := by rw [Duo.Tuned,h]

theorem full_size {u : Word} (h : u.length=12885098495) :
    ((List.ofFn (Duo.program u).rules).map List.length).sum=206161576048 := by
  rw [Duo.lengths,h]
  decide +kernel

theorem length_bound (h : (enlarge a).size c=12885098496) (w : List α) :
    (Duo.tape (input a c w)).length=
      3*(Weave.input (Latch.input a c w)).length+309242363904 := by
  rw [Duo.size,input_length,h,Weave.length]
  omega

namespace Script
open Latch.Script (alphabet controller cells)

def P := Edge.P alphabet controller
def program := Duo.program P

theorem length : P.length=12885098495 :=
  program_length alphabet controller Latch.Script.header_length

theorem tuned : Duo.Tuned P := tune length

theorem total : ((List.ofFn program.rules).map List.length).sum=206161576048 :=
  full_size length

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def word := input alphabet controller (cells q s)
def tape := Duo.tape (word q s)

theorem width : (tape q s).length=3*(Latch.Script.tape q s).length+309242363904 :=
  length_bound alphabet controller Latch.Script.header_length (cells q s)

theorem certificate :
    Emitter P (word q s) (Halts (Two.step q) (Two.stopped q) s) ∧
      (¬ Halts (Two.step q) (Two.stopped q) s → Last P (word q s)) := by
  obtain ⟨safe,h⟩ := Bobbin.Script.Deck.correct Bobbin.Script.program (Bobbin.Script.initial q s)
  exact certify alphabet controller (Bobbin.Script.Deck.nonempty Bobbin.Script.program)
    (Bobbin.Script.Deck.present (Bobbin.Script.initial q s)) safe (h.trans (Bobbin.Script.correct q s))

theorem correct : Emitter P (word q s) (Halts (Two.step q) (Two.stopped q) s) :=
  (certificate q s).1

theorem last : ¬ Halts (Two.step q) (Two.stopped q) s → Last P (word q s) :=
  (certificate q s).2

theorem hits (lit : Bool) (d : Nat) :
    Duo.hits lit d (Duo.pulses P (word q s) lit d) ↔ Halts (Two.step q) (Two.stopped q) s :=
  Duo.hit_iff tuned (correct q s) (last q s) lit d

theorem pair (lit : Bool) (d : Nat) :
    Duo.pair lit (Duo.pulses P (word q s) lit d) ↔ Halts (Two.step q) (Two.stopped q) s :=
  Duo.pair_iff tuned (correct q s) (last q s) lit d

theorem persists (lit : Bool) (d bound : Nat) :
    (∃a b,bound≤a ∧ TrackChime.adjacent (Duo.pulses P (word q s) lit d) a b ∧
      a%7=(d+Duo.left lit)%7 ∧ b%7=(d+Duo.right lit)%7) ↔
    Halts (Two.step q) (Two.stopped q) s :=
  Duo.persists tuned (correct q s) (last q s) lit d bound

end Script

end Rule30.DoubleRelay.Bobbin.Track.Latch.Edge
