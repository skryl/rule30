import Rule30.QueueVetoConvoyClock

/-! At least 187 rays separate the third operand from a head
96 commands later. The full sender test fits in that space. -/
namespace Rule30.QueueVeto.Convoy
open Rotor.Front.Pair.Compass hiding after
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)
open Siren (packet Tape Cell plain after)
set_option maxRecDepth 8192
open Delivery (flight kind toe mouth duration wait span Passage Ready value
  Stock response switch)

structure Saved (c : Clock) (w : Slot) : Prop where
  speed : c.P=w.c.P
  kept : ∀i≥w.j-175,c.x i=w.seed i

variable {c : Clock} {w : Slot}

theorem Slot.saved (v : Slot) : Saved v.clock v := ⟨rfl,fun _ _ => rfl⟩

theorem Saved.taps (s : Saved c w) :
    c.tap (w.i+1)=w.r ∧ c.tap (w.i+2)=w.middle ∧ c.tap (w.i+3)=w.l := by
  have h (k : Nat) (p : w.j-175≤w.clock.tap k) :
      c.tap k=w.clock.tap k := by
    refine (c.change k).unique ?_
    rw [Clock.row,s.speed]
    exact Copper.GuardMeet.transfer (w.clock.change k) (fun i u => s.kept _ (by omega))
  have a := w.distances
  rw [h _ (by rw [w.taps.1];omega),h _ (by rw [w.taps.2.1];omega),
    h _ (by rw [w.taps.2.2];omega)]
  exact w.taps

theorem Saved.retain (s : Saved c w) (v : Slot) (e : v.c=c)
    (d : 5≤w.i) (l : w.i+96≤v.i) : Saved v.clock w := by
  have m : v.r<w.j-175 := by
    have b := Stride.density c (w.i+3) 94 (Nat.le_trans (by decide : 94≤2^7)
      (Nat.pow_le_pow_right (by decide) (by omega)))
    have u : c.tap (v.i+1)≤c.tap (w.i+3+94) := by
      rcases Nat.eq_or_lt_of_le (show w.i+3+94≤v.i+1 by omega) with z|z
      · rw [z];exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing z)
    have g := w.distances
    rw [s.taps.2.2] at b
    change v.c.tap (v.i+1)<_
    rw [e]
    omega
  refine ⟨?_,fun i a => (v.above i (by omega)).trans ?_⟩
  · change v.c.P=_
    rw [e,s.speed]
  rw [e]
  exact s.kept _ a

theorem Saved.atLaunch (s : Saved c w) :
    ∀i≥w.j-175,frame c.x w.t i=frame w.seed w.t i := by
  intro i l
  rw [Ruler.same s.kept _ _ l]

theorem Saved.path (s : Saved c w) :
    Passage (frame c.x w.t) w.r w.g w.a w.b :=
  w.path.keep (fun i u => s.atLaunch _ (by unfold Slot.j;omega))

def meeting (c : Clock) (w : Slot) := frame (frame c.x w.t) (flight w.g)
def result (c : Clock) (w : Slot) := frame (meeting c w) (wait (kind w.g))
def edited (c : Clock) (w : Slot) :=
    frame (switch (meeting c w) w.j (kind w.g)) (wait (kind w.g))

theorem Saved.gate (s : Saved c w) :
    Ready (meeting c w) w.j (kind w.g) w.a w.b := s.path.meet

theorem Saved.stock (s : Saved c w) : Stock (result c w) w.j := by
  intro i l h
  rw [result,meeting,←Ruler.add]
  change frame (frame c.x w.t) w.endAt i=_
  rw [Ruler.same s.atLaunch _ _ l,←Ruler.add,←Slot.atWire,Slot.seed,Copper.plug,Copper.lower _ _ _ _ _ h]

theorem Saved.response (s : Saved c w) :
    result c w w.j=value w.a w.b ∧ edited c w w.j=value w.a (!w.b) ∧
    response (result c w) w.j (value w.a w.b) ∧
    response (edited c w) w.j (value w.a (!w.b)) := by
  have u : Stock (edited c w) w.j := by
    intro i l h
    exact (s.gate.retained _ (Nat.le_refl _) _ h).trans (s.stock i l h)
  exact ⟨s.gate.output,s.gate.swapped.output,s.stock.result _ s.gate.output,
    u.result _ s.gate.swapped.output⟩


theorem Saved.triple (s : Saved c w) :
    frame c.x w.t (c.tap (w.i+1))=w.a ∧ frame c.x w.t (c.tap (w.i+2))=false ∧
    frame c.x w.t (c.tap (w.i+3))=w.b := by
  rw [s.taps.1,s.taps.2.1,s.taps.2.2]
  have z := w.distances
  exact ⟨s.path.head,s.path.blank _ z.2.1 z.2.2.1,s.path.next⟩

end Rule30.QueueVeto.Convoy
