import Rule30.CompassDuetSuffix

/-!
The physical observer recovers the header from seven sites in
the future light cone. At a common comparison one raw sample
settles every trial up to and including the short return.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Duet
open Radix (Program)
open Ruler (frame)
open HeadContact (Stops probe)

def detector (y : Row) : Panel := Chime.clocked 7 y
def event (y : Row) (t : Nat) := (detector y).event y t

theorem detected (b : Bool) (n : Nat) : detector ((device b).row n)=device b := by
  change Chime.device (Tally.stored (header b).length 1 ((Chime.device (header b)).row n))=_
  rw [Chime.retained];rfl

theorem raw (b : Bool) (y : Row) :
    (device b).raw y=Rule30.run y 14336 14318 := by
  rw [Panel.raw,spacing,line,frame]
  rw [show (-18:Int)+↑(2048*7:Nat)=14318 by decide]

theorem gate (b : Bool) (p : Program) (x : Nat) :
    Rule30.run ((device b).row (entry p (2*x))) 14336 14318=
      (!b && !(upper p x).testBit 0) := by
  rw [←raw b,(device b).signal,mode]

theorem short (b : Bool) : (device b).last 0=67584 ∧ (device b).delay 0=67584 := by
  have u : (device b).last 0=67584 := by
    rw [Sweep.Panel.last,spacing,Chime.fast]
  exact ⟨u,u⟩

def agrees (y : Row) (b : Bool) (n : Nat) := ∀ j≥ -18, y j=(device b).row n j

theorem recognized {y : Row} {b : Bool} {n : Nat} (g : agrees y b n) :
    detector y=device b := by
  have h : Tally.stored 7 1 y=Tally.stored 7 1 ((device b).row n) := by
    unfold Tally.stored
    apply congrArg List.ofFn
    funext i
    exact Ruler.same g _ _ (by omega)
  rw [←detected b n]
  unfold detector Chime.clocked
  rw [h]

theorem stop {y : Row} {b : Bool} {n : Nat} (g : agrees y b n) (h : 0=Gray.index n) :
    Stops y (device b).source ((device b).distance 0) := by
  let q := device b
  have a := q.stop h
  have e := (q.geometry 0).2.1
  have t : -18<q.tap 0 := by rw [←line b];exact q.decreasing (by decide)
  have f (j : Nat) (u : j≤q.distance 0) :
      probe y q.source j=probe (q.row n) q.source j := by
    rw [probe,probe]
    have v : frame y (j/2) (q.source-↑j)=frame (q.row n) (j/2) (q.source-↑j) :=
      Ruler.same g _ _ (by omega)
    rw [v]
  exact ⟨fun j u v => (f j (Nat.le_of_lt v)).trans (a.1 j u v),(f _ (Nat.le_refl _)).trans a.2⟩

theorem initial {p : Program} {x : Nat} (h : (upper p x).testBit 0=false)
    {y : Row} {b : Bool} (g : agrees y b (entry p (2*x))) :
    Rule30.run y 14336 14318=(!b) ∧
      ∀ t≤135168, event y t=(b && decide (t=67584)) := by
  have z : (device b).raw y=(!b) := by
    rw [Panel.raw,line,Ruler.same g _ _ (Int.le_refl _)]
    have u := ((device b).reads h).1
    rw [Panel.raw,line,mode] at u
    exact u
  refine ⟨(raw b y).symm.trans z,?_⟩
  intro t v
  rw [event,recognized g,Panel.event,(device b).observed (stop g (starting p x)),
    Panel.probe,if_pos rfl,z,(short b).1,(short b).2,if_neg (by omega : ¬2*67584<t)]
  cases b <;> by_cases u : t=67584 <;> simp [u]

end Rule30.Rotor.Front.Pair.Compass.Duet
