import Rule30.QueueVetoDeliveryDecision

/-! Each new installation changes the lower rays only. A sufficiently
later pair leaves the full 72-tick test of every earlier gate intact. -/
namespace Rule30.QueueVeto.Delivery
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal hiding First
open Queue.Fast (Clock)
open Queue.Binary (age body parse Move elapsed)
open Queue.Flare.Focus.Path (state live plus successor)
open Pulse (Word)
open Ruler (frame)

structure Saved (c : Clock) (w : Job) : Prop where
  speed : c.P=w.c.P
  kept : ∀i≥w.stage.j-175,c.x i=w.seed i

variable {c : Clock} {w : Job}

theorem Job.saved (v : Job) : Saved v.clock v := ⟨rfl,fun _ _ => rfl⟩

theorem Saved.taps (s : Saved c w) :
    c.tap (w.i+1)=w.stage.r ∧ c.tap (w.i+2)=w.stage.l := by
  have h (k : Nat) (p : w.stage.j-175≤w.clock.tap k) :
      c.tap k=w.clock.tap k := by
    refine (c.change k).unique ?_
    rw [Clock.row,s.speed]
    exact Copper.GuardMeet.transfer (w.clock.change k) (fun i u => s.kept _ (by omega))
  have a := w.stage.distances
  rw [h _ (by rw [w.taps.1];omega),h _ (by rw [w.taps.2];omega)]
  exact w.taps

theorem Saved.retain (s : Saved c w) (v : Job) (e : v.c=c)
    (d : 5≤w.i) (l : w.i+96≤v.i) : Saved v.clock w := by
  have m : v.stage.r<w.stage.j-175 := by
    have b := Stride.density c (w.i+2) 95 (Nat.le_trans (by decide : 95≤2^7)
      (Nat.pow_le_pow_right (by decide) (by omega)))
    have u : c.tap (v.i+1)≤c.tap (w.i+2+95) := by
      rcases Nat.eq_or_lt_of_le (show w.i+2+95≤v.i+1 by omega) with z|z
      · rw [z];exact Int.le_refl _
      exact Int.le_of_lt (c.decreasing z)
    have g := w.stage.distances
    rw [s.taps.2] at b
    change v.c.tap (v.i+1)<_
    rw [e]
    omega
  refine ⟨?_,fun i a => (v.upper i (by omega)).trans ?_⟩
  · change v.c.P=_
    rw [e,s.speed]
  rw [e]
  exact s.kept _ a

theorem Saved.atLaunch (s : Saved c w) :
    ∀i≥w.stage.j-175,frame c.x w.t i=w.stage.plate i := by
  intro i l
  rw [Ruler.same s.kept _ _ l,w.actual]

theorem Saved.path (s : Saved c w) :
    Passage (frame c.x w.t) w.stage.r w.stage.g w.a w.b :=
  w.stage.path.keep (fun i u => s.atLaunch _ (by unfold Stage.j;omega))

def meeting (c : Clock) (w : Job) := frame (frame c.x w.t) (flight w.stage.g)
def result (c : Clock) (w : Job) := frame (meeting c w) (wait (kind w.stage.g))
def edited (c : Clock) (w : Job) :=
    frame (switch (meeting c w) w.stage.j (kind w.stage.g)) (wait (kind w.stage.g))

theorem Saved.gate (s : Saved c w) :
    Ready (meeting c w) w.stage.j (kind w.stage.g) w.a w.b := s.path.meet

theorem Saved.stock (s : Saved c w) : Stock (result c w) w.stage.j := by
  intro i l h
  rw [result,meeting,←Ruler.add]
  change frame (frame c.x w.t) w.stage.endAt i=_
  rw [Ruler.same s.atLaunch _ _ l,Stage.plate,Copper.plug,Copper.lower _ _ _ _ _ h]

theorem Saved.response (s : Saved c w) :
    result c w w.stage.j=value w.a w.b ∧ edited c w w.stage.j=value w.a (!w.b) ∧
    response (result c w) w.stage.j (value w.a w.b) ∧
    response (edited c w) w.stage.j (value w.a (!w.b)) := by
  have u : Stock (edited c w) w.stage.j := by
    intro i l h
    exact (s.gate.retained _ (Nat.le_refl _) _ h).trans (s.stock i l h)
  exact ⟨s.gate.output,s.gate.swapped.output,s.stock.result _ s.gate.output,
    u.result _ s.gate.swapped.output⟩

end Rule30.QueueVeto.Delivery
