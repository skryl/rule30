import Rule30.GridRevisitVisitQuadPulseBeatMeetFeed
import Rule30.BobbinLogicTailBoundaryPulseMeet

/-!
A 223-ray gate from the countdown and parity input to a fresh standard marker. Any western continuation may follow the gate. Truncating the installer after a prescribed finite payload preserves that whole payload at handoff.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane
open Arithmetic (Agree)
open Twin.Stage
open Field

def plate (b : Bool) (s : Tape) := layout b (Field.Pair.BoundaryPulse.Meet.load s)

variable {x s u v : Tape} {n m : Nat} {a b z : Bool}

theorem Arrived.marker (h : Arrived x n (Field.Pair.BoundaryPulse.Meet.load s) z) :
    Mark (steps x 36) (n+223) (Field.register (!z)) ∧ drop (steps x 36) (n+223)=s :=
  Field.Pair.BoundaryPulse.Meet.run (by omega : 2≤n+157) h.more h.tail

theorem marker (hn : 2≤n) (f : Future x n (trigger a)) (d : drop x n=plate b s) :
    Mark (steps x 140) (n+223) (Field.register (!(a && b))) ∧ drop (steps x 140) (n+223)=s := by
  rw [show 140=104+36 by rfl,steps_add]
  exact (receive hn f d).marker

theorem forceMarker (hn : 2≤n) (f : Future x n (trigger a)) (d : drop x n=plate b s) (v : Bool) :
    let y := RingScan.replace (steps x 40) (n+30) v
    Mark (steps y 100) (n+223) (Field.register (!v)) ∧ drop (steps y 100) (n+223)=s := by
  dsimp only
  rw [show 100=64+36 by rfl,steps_add]
  exact (trial hn f d v).marker

private theorem split {d : Nat} (h : Agree (d+m) x (Rec.concat u d v)) :
    x=Rec.concat u d (drop x d) ∧ Agree m (drop x d) v := by
  constructor
  · funext j
    by_cases l : j<d
    · rw [h j (by omega),Rec.concat,Rec.concat,if_pos l,if_pos l]
    rw [Rec.concat,if_neg l,drop,Nat.add_sub_of_le (by omega)]
  intro j l
  exact (h (d+j) (by omega)).trans (congrFun (Rec.tail _ _ _) j)

private theorem undo {t : Trace} (h : Agree m x (Repeat.unscan t v)) :
    Agree m (fillTrace t x) v := fun j l =>
  (fillLocalMany h t j l).trans (congrFun (Repeat.packed _ _) j)

theorem extend (h : Agree (223+m) x (plate b s)) :
    ∃s',x=plate b s' ∧ Agree m s' s := by
  rw [show 223+m=31+(126+(66+m)) by omega] at h
  obtain ⟨r,e⟩ := split (d:=31) (u:=(Toggle.word b).testBit)
    (v:=receiver (Field.Pair.BoundaryPulse.Meet.load s)) h
  obtain ⟨q,g⟩ := split (d:=126) (u:=word.testBit)
    (v:=Repeat.unscan pilot.reverse (next (Field.Pair.BoundaryPulse.Meet.load s))) e
  let t := fillTrace after.reverse (fillTrace pilot.reverse (drop (drop x 31) 126))
  have w : Agree (66+m) t (Field.Pair.BoundaryPulse.Meet.load s) := undo (undo g)
  obtain ⟨s',p⟩ := Field.Pair.BoundaryPulse.Meet.extend t s (fun j l => w j (by omega))
  refine ⟨s',?_,?_⟩
  · rw [plate,layout,receiver,next,←p]
    unfold t
    rw [Repeat.unpacked,Repeat.unpacked,←q,←r]
  rw [p] at w
  have tail (a : Tape) : drop (Field.Pair.BoundaryPulse.Meet.load a) 66=reserve 3 a := by
    rw [show 66=4+Field.width Field.Pair.BoundaryPulse.Meet.bridge by rfl,Rec.split,
      Field.Pair.BoundaryPulse.Meet.load,Rec.tail]
    funext j
    exact Field.late _ _ _
  have z : Agree m (reserve 3 s') (reserve 3 s) := by
    rw [←tail,←tail]
    exact fun j l => w _ (by omega)
  have u := undo z
  rwa [reserve,Repeat.packed] at u

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
