import Rule30.CompassBellBridgePair
import Rule30.CompassBellBridgePeriod

/-!
Two adjacent cells can test the return of an arbitrary number of
rays, odd or even. Both positions stay fixed throughout each test.
-/
namespace Rule30.StationGap
open Ruler (frame)

def Reads (x : Row) (j : Int) (n : Nat) :=
  Ring x j (n/2) ∧ (n%2=1 → run x (n/2) (j-1)=false)

theorem interval (x : Row) (j : Int) (n : Nat) :
    Reads x (j-↑(n/2)) n ↔ (∀ i, j-↑n≤i → i<j → x i=false) ∧ x j=true := by
  rw [Reads,report,Int.sub_add_cancel]
  constructor
  · rintro ⟨⟨g,h⟩,a⟩
    refine ⟨?_,h⟩
    intro i lo hi
    by_cases wide : j-↑(n/2:Nat)-↑(n/2:Nat)≤i
    · exact g i wide (by omega)
    rw [show i=j-↑(n/2:Nat)-1-↑(n/2:Nat) by omega,←g.edges.1]
    exact a (by omega)
  rintro ⟨r,v⟩
  have g : Gap x (j-↑(n/2:Nat)) (n/2) := fun i lo hi => r i (by omega) (by omega)
  refine ⟨⟨g,v⟩,?_⟩
  intro odd
  rw [g.edges.1]
  exact r _ (by omega) (by omega)

theorem at_time (x : Row) (t n : Nat) (r : Int) :
    Reads (run x t) (r+↑t-↑(n/2)) n ↔
      (∀ i, r-↑n≤i → i<r → frame x t i=false) ∧ frame x t r=true := by
  rw [interval]
  apply and_congr_left
  intro _
  constructor
  · intro g i lo hi
    exact g (i+↑t) (by omega) (by omega)
  intro g i lo hi
  have e := g (i-↑t) (by omega) (by omega)
  rwa [frame,Int.sub_add_cancel] at e

end Rule30.StationGap

namespace Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
open StationGap (Reads)
open Ruler (frame)

def test (x : Row) (d : Nat) := Reads x (-↑(d/2)) d

theorem channel (t d : Nat) : test (frame seed t) d ↔ Clear t d := by
  rw [test,show -(↑(d/2):Int)=0-↑(d/2) by omega,StationGap.interval,Int.zero_sub]
  rfl

theorem sensors (s t d : Nat) :
    Reads (run (frame seed s) t) (↑t-↑(d/2)) d ↔ Clear (s+t) d := by
  rw [show (↑t:Int)-↑(d/2)=0+↑t-↑(d/2) by omega,StationGap.at_time,
    ←Ruler.add,Int.zero_sub]
  rfl

theorem clockless (k : Nat) :
    ∃ d, 12≤d ∧ ∀ s t : Nat,
      Reads (run (frame seed s) t) (↑t-↑(d/2)) d ↔ 416*2^k ∣ s+t := by
  obtain ⟨d,l,_,p⟩ := every_period k
  exact ⟨d,l,fun s t => (sensors s t d).trans (p _)⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Bridge
