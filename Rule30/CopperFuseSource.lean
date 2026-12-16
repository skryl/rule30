import Rule30.CopperFuseLeft

/-! All four queues remain live through the read. Their generated head pair
decides both occurrence of the marker and eventual exhaustion. -/
namespace Rule30.Copper.Fuse
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Flag (program cfg mark carries detected cell blank emit pad boot lead carrier data rep)
open Duo (active negative)
variable (n : Nat) (a b : Bool)

theorem alive (i : Nat) (l : i≤count n) : ¬CTS.halted (current n a b i) := by
  by_cases e : i<stage n
  · exact Flag.survives (CTS.initial program (input n a b)) i (by
      change i<(input n a b).length;rw [lengthInput];omega)
  by_cases p : i=count n
  · rw [p]
    obtain ⟨v,h⟩ := tapPair n a b
    rw [h];exact fun z => List.cons_ne_nil _ _ z
  rw [show i=stage n+(i-stage n) by omega,current,state,plus]
  apply Flag.survives (current n a b (stage n))
  rw [written]
  change i-stage n<(extension n a++payload n true b).length
  rw [List.length_append,lengthPayload]
  unfold count at l p;omega

theorem lives (i : Nat) (l : ¬active a b ∨ i≤count n) :
    live program (input n a b) (i+1) := by
  intro j h
  rcases l with g|u
  · obtain ⟨rfl,rfl⟩ := negative g
    exact (continuing n j).1
  exact alive _ _ _ _ (by omega)

theorem outcome :
    let s := CTS.initial program (input n a b)
    (Halts CTS.next CTS.halted s ↔ active a b) ∧
    (Halts CTS.next detected s ↔ active a b) := by
  by_cases h : active a b
  · have e : CTS.halted (current n a b (stop n+extraSteps a b)) := by rw [empty _ _ _ h];rfl
    exact ⟨iff_of_true ⟨_,e⟩ h,iff_of_true ⟨count n,(marked _ _ _).mpr h⟩ h⟩
  obtain ⟨rfl,rfl⟩ := negative h
  exact ⟨iff_of_false (fun ⟨i,g⟩ => (continuing n i).1 g) h,
    iff_of_false (fun ⟨i,g⟩ => (continuing n i).2 g) h⟩

theorem repeated (j : Nat) (l : j<n) :
    let i := stage n+18+7*j+6
    let u := data (n-(j+1))++record false b++data j
    i<count n ∧
    current n false b i=cfg 0 (true::u) ∧
    current n false b (i+1)=cfg 1 (u++cell) := by
  have h : current n false b (stage n+18+7*j+6)=
      cfg 0 (true::(data (n-(j+1))++record false b++data j)) := by
    rw [current,state,plus]
    change iterateSource CTS.next (current n false b (stage n+18+7*j)) _=_
    rw [progress _ _ _ (by omega),show n-j=n-(j+1)+1 by omega]
    simp [data,rep,cell,iterateSource,cfg,CTS.next,program,List.append_assoc]
    <;> rfl
  dsimp only
  refine ⟨by unfold count pass;omega,h,?_⟩
  rw [current,successor,←current,h]
  rfl

end Rule30.Copper.Fuse
