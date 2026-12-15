import Rule30.CompassGrowthCounterRaceDivisionEdit

/-!
Four ticks after a cold return, a single change to the newly
regenerated marker forces a first alarm sixteen ticks later.
Further scheduled probes remain installed throughout the test.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
open Queue.Flare (lit)
open Beacon (Marker)
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)

variable {z : Row}

private theorem tag (i : Fin 512) (h : (limit 10).testBit i.val=true) :
    i.val.testBit 0=true ∧ i.val.testBit 1=true ∧ i.val.testBit 2=false ∧
      i.val.testBit 3=false ∧ i.val.testBit 4=false := by
  decide +revert +kernel

theorem stamped (f : Held z 10) : Marker z 0 := by
  have g := tag ⟨word z (Queue.Flare.gate 0) 9,short ..⟩ f.2
  dsimp only at g
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide)] at g
  refine ⟨?_,g.2.2.1,?_,?_⟩
  · intro i hi
    by_cases d : i<Queue.Flare.gate 0
    · rw [f.1 _ d]
      apply Queue.Flare.same
      unfold color Beacon.edge Queue.Flare.gate
      omega
    rcases show i=Queue.Flare.gate 0+↑(0:Nat) ∨ i=Queue.Flare.gate 0+↑(1:Nat) by unfold Beacon.edge at hi;omega with h|h
    · rw [h,g.1,show 124+(Queue.Flare.gate 0+↑(0:Nat)-Beacon.edge 0)=122 by unfold Beacon.edge;omega]
      decide
    rw [h,g.2.1,show 124+(Queue.Flare.gate 0+↑(1:Nat)-Beacon.edge 0)=123 by unfold Beacon.edge;omega]
    decide
  · rw [show Beacon.edge 0+1=Queue.Flare.gate 0+↑(3:Nat) by unfold Beacon.edge;omega]
    exact g.2.2.2.1
  rw [show Beacon.edge 0+2=Queue.Flare.gate 0+↑(4:Nat) by unfold Beacon.edge;omega]
  exact g.2.2.2.2


def ColdTrial (w : Row) :=
  w 8=false ∧ w 9=false ∧ w 10=false ∧
    (∀ t≤16,¬detector.fires (run w t)) ∧ Queue.Flare.first (Growth.replace w 8 true) 16

theorem checked {p s : Nat} {ns : List Nat} (a : Ready p s ns z)
    (g : Spaced p s ns) (q : s%11=6) : ColdTrial (run z 4) := by
  have e := a.2.after 4
  rw [show (s+4)%11=10 by omega] at e
  have f := stamped e
  have b : Agree (run z 4) (run (mask s z) 4) := by
    intro j l
    apply light_cone
    intro i u _
    rw [mask]
    split
    · rename_i h
      rw [a.1 _ h,clear_seam g (by omega)]
    rfl
  refine ⟨(b _ (by decide)).trans f.one,(b _ (by decide)).trans f.two,
    (b _ (by decide)).trans f.three,?_,?_⟩
  · intro t h r
    exact (heldAfter e (by decide) t).1.quiet (by decide) (by unfold color;omega)
      ((b.same (by omega)).mp ((Stop.fires _).mp r))
  apply (b.set 8 true).first (by decide)
  exact ⟨(Stop.fires _).mp f.signal.1,fun t h r => f.signal.2 t h ((Stop.fires _).mpr r)⟩

variable {p s m y n : Nat} {ns : List Nat}

theorem Gate.regenerated (a : Gate p s m n ns z) (g : Spaced p (finish p n) ns)
    (e : send (phase n)=false) : ColdTrial (run z (tickAt p s n+15)) := by
  have f := a.roomFor a.bound
  have b := checked (a.ready.tail (by omega) g e) g (by unfold finish visit base;omega)
  rw [←run_add,show gap p s n+4=tickAt p s n+15 by unfold tickAt gap finish;omega] at b
  exact b

theorem drained (a : Drain p s m y z) (h : hit (phase y)=false) :
    ColdTrial (run z (tickAt p s (m+y)+15)) := by
  have g := spaced a.room y
  rw [unfold_probes,Spaced] at g
  exact a.regenerated g.2 ((flag a.room.1 _).trans h)

theorem refilled (a : Refill p s m y z) (h : alignment m) :
    ColdTrial (run z (tickAt p s (lastX m y)+15)) :=
  a.regenerated (spaced (reset_ok h p y) _) (refill_cold h y)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division
