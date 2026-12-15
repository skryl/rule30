import Rule30.CompassGrowthCounterRaceCancelResult

/-!
Every eleventh tick after entry exposes the same zero at site
eight. Restoring the reference value there launches a fresh
signal on any visit. The test is independent of the upper suffix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (bit same)
open Center (word_bit)
open Center.Reverse (word short)
open Stop (detector)
open Beacon (Marker)

variable {z : Row}

private theorem mask (i : Fin 512) (h : (limit 10).testBit i.val=true) :
    i.val.testBit 0=true ∧ i.val.testBit 1=true ∧ i.val.testBit 2=false ∧
      i.val.testBit 3=false ∧ i.val.testBit 4=false := by
  decide +revert +kernel

theorem recurs (a : stable z) {t : Nat} (e : (3+t)%11=10) : Marker (run z t) 0 := by
  have f := a t
  rw [e] at f
  have g := mask ⟨word (run z t) (Queue.Flare.gate 0) 9,short ..⟩ f.2
  dsimp only at g
  rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide),
    word_bit _ _ (by decide),word_bit _ _ (by decide)] at g
  refine ⟨?_,g.2.2.1,?_,?_⟩
  · intro i hi
    by_cases d : i<Queue.Flare.gate 0
    · rw [f.1 _ d]
      apply same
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

theorem recurring (h : stable z) (m : Nat) : Marker (run z (7+11*m)) 0 :=
  recurs h (by omega)

theorem persistent (h : stable z) (m : Nat) :
    let u := run z (7+11*m)
    let v := Growth.replace u 8 true
    u 8=false ∧ ¬detector.eventually u ∧ detector.fires (run v 16) ∧
      ∀ t<16,¬detector.fires (run v t) := by
  have f := recurring h m
  refine ⟨f.one,?_,f.signal⟩
  rintro ⟨t,q⟩
  exact quiet h ⟨7+11*m+t,by rw [run_add];exact q⟩

theorem afterTie (x m : Nat) :
    let z := run (seed x x) (meet x+7+11*m)
    z 8=false ∧ ¬detector.eventually z ∧
      Queue.Flare.first (Growth.replace z 8 true) 16 := by
  rw [Nat.add_assoc,run_add]
  obtain ⟨a,b,c,d⟩ := persistent (caught x) m
  exact ⟨a,b,(Stop.fires _).mp c,fun t l f => d t l ((Stop.fires _).mpr f)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
