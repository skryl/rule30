import Rule30.TrackBeaconBalance

/-! In the first generation every selected zero/one phase maps
to an actual bit of the twelve-bit generated record. -/
namespace Rule30.TrackBeacon.Shuffle
open DoubleRelay.Bobbin
set_option Elab.async false

def head (w : Word) (t : Nat) :=
  (iterateSource CTS.next (CTS.initial Script.source w) t).tape.head?

theorem atHead {p : CTS.Program} {c : CTS.Config p} {t : Nat} {d : Bool}
    (h : c.tape[t]?=some d) : (iterateSource CTS.next c t).tape.head?=some d := by
  rcases c with ⟨i,w⟩
  obtain ⟨g,e⟩ := List.getElem?_eq_some_iff.mp h
  change t<w.length at g
  have a := Code.passBy (p:=p) i (w.take t) (w.drop t)
  rw [List.take_append_drop,List.length_take_of_le (Nat.le_of_lt g)] at a
  rw [a]
  change (w.drop t++_).head?=_
  rw [List.drop_eq_getElem_cons g]
  exact congrArg some e

def child (P u : Word) := Weave.middle (Weave.stream (Track.machine P).compile (false,u))

theorem generated (P : Word) (a : Bool) (u : Word) :
    child P (a::u)=(Track.Shape.bit a++[false,false,false,false])++child P u := by
  unfold child Weave.stream Weave.middle
  dsimp only
  rw [List.flatMap_cons,List.flatMap_append]
  cases a <;> rfl

theorem lifted (P u : Word) (j r : Nat) (l : r<2) :
    (child P u)[12*j+2+r]?=(Weave.input u)[8*j+r]? := by
  induction u generalizing j with
  | nil => rfl
  | cons b u ih =>
    rw [generated,Weave.input,List.flatMap_cons,←Weave.input]
    cases j with
    | zero =>
      rcases show r=0 ∨ r=1 by omega with rfl|rfl <;> cases b <;> rfl
    | succ j =>
      have a : (Track.Shape.bit b++[false,false,false,false]).length=12 := rfl
      have z : (Weave.letter b).length=8 := by cases b <;> rfl
      rw [List.getElem?_append_right (by rw [a];omega),a,
        List.getElem?_append_right (by rw [z];omega),z,
        show 12*(j+1)+2+r-12=12*j+2+r by omega,show 8*(j+1)+r-8=8*j+r by omega,ih]

theorem twice {u : Word} {q : Nat} {d : Bool} (h : (Weave.input u)[q]?=some d)
    (l : q%8<2) :
    head (Weave.input u) q=some d ∧
    head (Weave.input u) ((Weave.input u).length+(12*(q/8)+2+q%8))=some d := by
  refine ⟨atHead h,?_⟩
  rw [head,Weave.length,Code.plus,Script.source,←Track.Shape.start,Weave.middleAt]
  apply atHead
  change (child Script.payload u)[_]?=_
  rw [lifted _ _ _ _ l,show 8*(q/8)+q%8=q by omega,h]

end Rule30.TrackBeacon.Shuffle
