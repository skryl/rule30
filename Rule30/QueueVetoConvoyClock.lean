import Rule30.QueueVetoConvoySlot

/-! Verify the operating clock on the fitted row. At the real
launch all the intervening rays are clear, including the trailer
tap, and the third tap is at the western end of that region. -/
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
namespace Slot
variable (w : Slot)

theorem path : Passage (frame w.seed w.t) w.r w.g w.a w.b := by
  have d := w.distances
  refine ⟨by unfold g;have := w.mid.1;omega,w.kept _ (by omega),
    Ruler.same w.floorAnchor _ _ (Int.le_refl _),?_,?_⟩
  · intro i l h
    exact (w.kept i l).trans (w.clear i h)
  intro i l
  have a : w.j+↑i<w.l := by unfold j Slot.l mouth;omega
  change frame (frame w.seed w.t) (flight w.g) (w.j+↑i)=_
  rw [←Ruler.add,seed,Copper.plug,Ruler.same (Copper.upper _ _ _ _) _ _ (by omega),
    stem,Copper.lower _ _ _ _ _ a,tongue,show (w.j+↑i-w.j).toNat=i by omega]

theorem setup : Coupler.Panel (frame w.seed w.atWire) (w.j-31) :=
  (Coupler.panel _ true).free (fun _ _ => Copper.lower _ _ _ _ _ (by omega))

theorem panel : Coupler.Panel (run w.seed w.atWire) w.station := by
  constructor
  · intro i
    rw [station,show w.j-31+↑w.atWire-↑i=w.j-31-↑i+↑w.atWire by omega]
    exact w.setup.1 _
  intro i h
  rw [station,show w.j-31+↑w.atWire+1+↑i=w.j-31+1+↑i+↑w.atWire by omega]
  exact w.setup.2 _ h

theorem output : run w.seed w.atWire (w.station+31)=value w.a w.b := by
  have e := w.path.output
  rw [←Ruler.add] at e
  rw [station,show w.j-31+↑w.atWire+31=w.j+↑w.atWire by omega]
  exact e

theorem safe : w.floor≤w.c.d := by
  have h := w.distances
  have u := w.inside
  unfold floor station;omega

def clock : Clock where
  x := w.seed
  d := w.c.d
  P := w.c.P
  E := w.c.E
  B k := Copper.locate w.seed w.c.d w.floor (w.c.P*2^k)
  H i l := by
    have b (j : Int) (a : w.c.d≤j) : w.seed j=w.c.x j :=
      w.above j (Int.lt_of_lt_of_le w.inside a)
    rw [Ruler.same b _ _ l,b _ l,w.c.H _ l]
  L k := Copper.found (Copper.rewound w.panel.1) w.safe (w.dyad k)

theorem taps : w.clock.tap (w.i+1)=w.r ∧ w.clock.tap (w.i+2)=w.middle ∧
    w.clock.tap (w.i+3)=w.l := by
  have e (k : Nat) : Rightmost (frame (frame w.seed w.t) (w.c.P*2^k))
      (frame w.seed w.t) (w.clock.tap k) := by
    have f := Ruler.front (w.clock.change k) w.t
    rw [Clock.row,←Ruler.add,Nat.add_comm,Ruler.add] at f
    exact f
  have d := w.distances
  have m := e (w.i+2)
  have t : w.c.P*2^(w.i+2)=w.T+w.T := by
    rw [show w.i+2=w.i+1+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two]
    rfl
  rw [t] at m
  have u := e (w.i+3)
  rw [show w.i+3=w.i+2+1 by omega,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,t] at u
  exact ⟨(e (w.i+1)).unique (Copper.GuardMeet.transfer w.east
      (fun i l => w.kept _ (by omega))),
    m.unique (Copper.GuardMeet.transfer w.mid.2.2 (fun i l => w.kept _ (by omega))),
    u.unique (Copper.GuardMeet.transfer w.west.2.2 w.kept)⟩

end Slot
end Rule30.QueueVeto.Convoy
