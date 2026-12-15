import Rule30.CompassQueueFlarePanel

/-! One input tests a second-generation symbol. A separate family
supplies an unbounded number of possible first reports at one
length, together with a live silent computation. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Queue.Flare
open Queue.Flare.Cut (panel)
open Queue.Flare.Relay (target atStep Active)
open Pulse (Word)
open Relay (FirstMark sampleTape written output)

def Reject (w : Word) (k : Nat) :=
  let x := code.row w
  let y := Copy.flip (run x (tickAt k)) 10
  (∀ t≤tickAt k, ¬panel.fires (run x t)) ∧
  (∀ t≤tickAt k+16, ¬lit (run x t)) ∧ panel.fires y ∧ first y 16

def WrittenHit (w : Word) (k : Nat) :=
  let x := code.row w
  let y := Copy.flip (run x (tickAt k)) 10
  FirstMark w (3*k+1) ∧ w.length≤3*k+1 ∧
  (written w (3*k+1))[3*k+1-w.length]?=some true ∧
  seen x (tickAt k) ∧ first x (tickAt k+16) ∧ ¬panel.eventually y ∧ ¬rings y

theorem generatedHit {w : Word} {k : Nat} (p : FirstMark w (3*k+1))
    (l : w.length≤3*k+1) : (∀ i<k,Reject w i) ∧ WrittenHit w k :=
  ⟨fun i h => miss (fun j e => (p.1 _ (by omega)).2) (p.1 _ (by omega)).2,
    p,l,generated p l,hit p⟩

theorem grandchild :
    let w := [true,false]
    output w 0=[true] ∧ (atStep w 2).tape=[true] ∧ output w 2=[false,true] ∧
    (atStep w 4).tape=[true] ∧ Reject w 0 ∧ WrittenHit w 1 := by
  have e : FirstMark [true,false] (3*1+1) := by
    refine ⟨?_,⟨rfl,rfl⟩⟩
    intro j l
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      unfold Active CTS.halted Plan.Target.marked <;> decide +kernel
  have g := generatedHit e (by decide)
  exact ⟨rfl,rfl,rfl,rfl,g.1 0 (by decide),g.2⟩

theorem range (m : Nat) :
    let w := sampleTape m
    (∀ i,(w i).length=3*(m+1)+1) ∧
    (∀ i≤m+1,(∀ k<m+1+i,Reject (w i) k) ∧ WrittenHit (w i) (m+1+i)) ∧
    (∀ j,Active (atStep (w (m+2)) j)) ∧
    ¬panel.eventually (code.row (w (m+2))) ∧ ¬rings (code.row (w (m+2))) ∧
    ∀ k,Reject (w (m+2)) k := by
  have a := (Relay.noChoice m).1
  refine ⟨Relay.sameLength m,fun i l => generatedHit (Relay.firstChoice m i l).1
    (by rw [Relay.sameLength];omega),a,?_,?_,fun k => miss (fun j _ => (a j).2) (a _).2⟩
  · intro f
    obtain ⟨j,z⟩ := (localized _).mp f
    exact (a j).2 z
  rw [encoded]
  rcases Ribbon.all (sampleTape m (m+2)) with ⟨_,e⟩|⟨_,q,_⟩
  · exact silent e
  exact False.elim ((a _).2 q.2)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
