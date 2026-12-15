import Rule30.WatchHeadContact
import Rule30.CompassQueueBand

/-! The westbound 01 pulse at a Queue clearance. A single
physical bit during the passage distinguishes a collision from
a continuation, independent of the parity of the ray distance. -/
namespace Rule30.Copper

open Rotor.Front.Pair.Compass
open Queue (Panel)
open HeadContact (Clear Stops write)

def pair (x : Row) (s : Int) (t : Nat) :=
  run x t (s-↑t-1)=false ∧ run x t (s-↑t)=true

variable (q : Panel) (x : Row) (j : Nat)

theorem corridor (h : q.clear j x=true) :
    x q.source=true ∧ Clear x q.source (q.distance j) := by
  rw [Clear,(q.geometry j).2.1]
  exact (q.blank ..).mp h

theorem contact (h : q.touch x j) :
    Stops x q.source (q.distance j) := by
  obtain ⟨a,b⟩ := corridor q x j h.1
  rw [HeadContact.stops_iff a (q.geometry j).1,(q.geometry j).2.1]
  exact ⟨b,h.2⟩

theorem reach (l : Nat) (h : q.touch x l) (a : j+2≤l) :
    q.distance j+2≤q.distance l ∧ q.clear j x=true ∧
      x (q.tap j)=false ∧ x (q.tap j-1)=false := by
  have b := q.decreasing (show j+1<l by omega)
  have d := q.decreasing (show j<j+1 by omega)
  obtain ⟨_,e,_⟩ := q.geometry l
  obtain ⟨p,c,_⟩ := q.geometry j
  obtain ⟨f,g⟩ := (q.blank ..).mp h.1
  exact ⟨by omega,(q.blank ..).mpr ⟨f,fun i u v => g i (by omega) v⟩,
    g _ (by omega) (by omega),g _ (by omega) (by omega)⟩

theorem pulse (l : Nat) (h : q.touch x l) (a : j+2≤l ∨ j=l) :
    pair x q.source (q.distance j/2) ↔ j<l := by
  have g := (contact q x l h).contact ((q.blank ..).mp h.1).1
  rcases a with a|rfl
  · have d := (reach q x j l h a).1
    exact iff_of_true (g.1 _ (by omega)) (by omega)
  refine iff_of_false ?_ (Nat.lt_irrefl _)
  intro e
  have b := g.2
  split at b
  · rw [e.2] at b; contradiction
  · have w := b.1
    rw [e.1] at w
    contradiction

def site := q.source-↑(q.distance j/2)
def lag := (q.distance j+1)/2

theorem passage (h : q.clear j x=true) :
    run x (lag q j) (site q j)=(!x (q.tap j)) := by
  obtain ⟨a,b⟩ := corridor q x j h
  have w := b.complement a (q.geometry j).1
  unfold write Ruler.frame at w
  rw [show q.source-↑(q.distance j)+↑((q.distance j+1)/2:Nat)=site q j by
    unfold site;omega,(q.geometry j).2.1] at w
  exact w

end Rule30.Copper
