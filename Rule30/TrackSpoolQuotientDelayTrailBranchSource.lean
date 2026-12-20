import Rule30.TrackSpoolQuotientDelayTrailBranch

/-!
Keep the actual source word and its successor visible. This observation
uses only a fixed number of local cells plus one ray per unspent letter.
A change to the first written slot can reach both of the next two cells.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Trail
open Order (Word)
open HiddenTile HiddenTile.Relay
open Arithmetic (Unitriangular Transform)
open Ruler (frame)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open LampStop.Octave
open LampStop.Octave.Rank
open LampStop.Octave.Half
open HiddenFollow.Phase

namespace Branch

def observe (n : Nat) (x : Row) : CTS.Config Trail.table :=
  ⟨entry,(x (-21)::x (-29)::layout.value x 0 n)++Trail.slots x⟩

variable (a b c d v : Bool) (w : Word)

theorem result :
    let y := contact a b c d v w
    let z := frame y 19
    Head y a b c ∧ Blank y ∧
    z (-21)=d ∧ z (-29)=v ∧
    observe w.length z=CTS.next (CTS.next (CTS.next
      (Tag.state Trail.table entry (Trail.input a b c d (v::w))))) ∧
    frame z 1 (-21)=(d ^^ (a || b || c)) ∧
    frame z 5 (-29)=Routed.result a b c d v ∧ Routed.Effects z a b c d v := by
  obtain ⟨_,g,h,⟨l,r,s⟩,e,_⟩ := gate a b c d v w
  have k := safe a b c d v w 19 (by decide)
  refine ⟨g,h,l.2.1,r,?_,?_,?_,e⟩
  · dsimp only
    rw [observe,layout.recover k,Trail.writes l.1,l.2.1,r,sweep]
    cases a <;> cases b <;> cases c <;>
      simp [request,CTS.next,Trail.table,readyPhase,entry] <;> decide
  · dsimp only
    rw [←Ruler.add]
    exact l.2.2.2
  dsimp only
  rw [←Ruler.add]
  exact s

/-- In the empty rank case the first written slot changes two
successive letters, including the independent fifth letter. -/
theorem reach (d v : Bool) (w : Word) :
    let z := frame (contact false false false d v w) 19
    let u := put z (-19) true
    z (-19)=false ∧ z (-21)=d ∧ z (-29)=v ∧
    frame z 1 (-21)=d ∧ frame u 1 (-21)=(!d) ∧
    frame z 5 (-29)=(!v) ∧ frame u 5 (-29)=v := by
  obtain ⟨_,_,i,j,_,k,l,e⟩ := result false false false d v w
  have t := (gate false false false d v w).2.2.2.1.1.1.1
  have b := e.1
  have c := e.2.1
  dsimp only [Routed.flip] at b c
  rw [t] at b c
  refine ⟨t,i,j,?_,?_,?_,?_⟩
  · simpa using k
  · simpa using b
  · simpa [Routed.result] using l
  simpa [Routed.result] using c

end Branch
end Rule30.TrackSpool.Quotient.Delay.Trail
