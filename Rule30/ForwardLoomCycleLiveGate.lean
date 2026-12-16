import Rule30.ForwardLoomCycleLiveRun

/-! The live sentinel releases in the same phase and at the same
time as the finite one. Every surviving branch reaches the same
recurrent class, with all farther cells unconstrained. -/
namespace Rule30.ForwardLoom.Cycle.Live
open Seam
open Watched.Control (build Rail)

theorem sentinelWalk (o : Bool) :
    Walk (home (true ^^ o)) (sentinel o) (home false) := by
  have a : Walk (home (true ^^ o)) (returnPath o) (latched true) := by
    cases o
    · exact same true
    exact swap false
  intro y m
  exact Walk.join a (Walk.join (present true) (continueOn false)) m

theorem sentinelAlarm (o : Bool) {x : Nat} (h : low (home (false ^^ o)) x) :
    Strike (Live.scan o [] x) 11 := by
  have a : Walk (home (false ^^ o)) (returnPath o) (latched false) := by
    cases o
    · exact same false
    exact swap true
  change Strike (Recall.line (returnPath o++Cycle.tail false true) supply x) _
  rw [combine]
  have e := Walk.motion a (rhythmReturn o) (n:=9) rfl h
    (Recall.pre (Cycle.tail false true) supply)
  exact e.strike (trip (a h).2 supply false)

theorem sentinelQuiet (o : Bool) {x : Nat} (h : low (home (true ^^ o)) x) :
    ∃y,low (home false) y ∧ Route (Live.scan o [] x) 27 (state y) := by
  exact ⟨_,(sentinelWalk o h).2,Walk.motion (sentinelWalk o)
    (Cycle.next (rhythmReturn o) (rhythmTail false true)) rfl h supply⟩

theorem expose (o b : Bool) (w : Word) (x : Nat) :
    Live.scan o (b::w) x=Recall.line (Cycle.frame o b) (Live.rail (!o) w) x := by
  rw [Live.scan,Live.rail,Live.raw,Recall.append]
  rfl

theorem go {o q c : Bool} {x : Nat} (h : low (home (q ^^ o)) x)
    (e : hit q c=false) (w : Word) :
    ∃y,low (home (turn q c ^^ (!o))) y ∧
      Route (Live.scan o (c::w) x) 27 (Live.scan (!o) w y) := by
  rw [expose]
  exact ⟨_,(stepFrame o e h).2,Walk.motion (stepFrame o e) (rhythmFrame _ _) (Cycle.size _ _) h _⟩

theorem response {o q : Bool} {x : Nat} (h : low (home (q ^^ o)) x) (w : Word) :
    Answer (Live.scan o w x) 11 (first q w) := by
  induction w generalizing o q x with
  | nil =>
    cases q
    · exact sentinelAlarm o h
    obtain ⟨y,g,t⟩ := sentinelQuiet o h
    exact t.safe (silent g)
  | cons c w ih =>
    rw [first]
    split
    · rename_i e
      cases q <;> cases c <;> try contradiction
      rw [expose]
      exact loud h _
    rename_i e
    obtain ⟨y,k,t⟩ := Live.go h (Bool.eq_false_iff.mpr e) w
    exact t.advance (ih k) rfl

theorem answer (w : Word) : Answer (Live.input w) 11 (first false w) :=
  Live.response (o:=false) (q:=false) startValue w

end Rule30.ForwardLoom.Cycle.Live
