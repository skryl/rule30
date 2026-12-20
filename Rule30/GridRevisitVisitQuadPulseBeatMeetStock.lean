import Rule30.GridRevisitVisitQuadPulseBeatMeetInfinite

/-!
Both growth choices use common positive and negative exteriors. The output suffix fixes the far input suffix even for a completely unknown trace at the moving cut.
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
open Three (East western)
open Ruler (frame)

def edge (h k : Nat) := width h+223+152*(96*k+140)

theorem reverseTail {x : Row} {t r : Nat} (q : drop (western (frame x t)) r=Wake.stock) :
    drop (western x) (r+152*t)=Wake.stream t := by
  let n := 2*t+2
  have v := view x n
  have e := ((v.advance t).tail (w:=r) (by unfold n;omega)).trans q
  rw [Repeat.before,v.tail (by omega)] at e
  let u := trace (steps (crop x n) t) (n+r) t
  have d : Repeat.unscan u Wake.stock=drop (western x) r := by
    rw [←e,Repeat.unpacked]
  have f : drop Wake.stock 0=Wake.stream 0 := by funext i;rw [drop,Nat.zero_add];rfl
  have p := Wake.clear f u
  rw [d,Nat.zero_add,Nat.zero_add,show u.length=t from Counter.size _ _ _] at p
  rw [Rec.split];exact p

theorem commonPhase (t : Nat) (l : t%12=8) : Wake.stream t=Wake.stream 8 := by
  have e (w : List Bool) : Wake.field t w empty=Wake.field 8 w empty := by
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [Wake.field,Wake.field,ih]
      simp only [Wake.value,Wake.small,TwentyThree.ArrayBit.Parallel.Ripple.wheel,l]
  funext i
  rw [Wake.stream,Wake.stream,e]

theorem outside (h k : Nat) (l : k≤h) (b : Bool) :
    East (start h k b) 4 ∧ drop (western (start h k b)) (edge h k)=Wake.stream 8 ∧
      edge h k%152=107 := by
  have d := ((forever l b).2.1 0).2
  rw [Nat.mul_zero,Ruler.origin,Nat.add_zero] at d
  exact ⟨(initial _ _ _ _).1,(reverseTail d).trans (commonPhase _ (by omega)),
    by unfold edge width port;omega⟩

end Quad.Pulse.Beat.Toggle.Meet.Lane

end Rule30.Grid.Revisit.Visit
