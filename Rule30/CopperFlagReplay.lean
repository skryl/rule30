import Rule30.CopperFlagRead

/-! After the marked write, each of the n later generated-cell reads
causes a fresh physical append with its own Binary duration. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)
open Loop (Setup)
open Queue.Binary (parse Move)
set_option maxRecDepth 4096
variable (n : Nat)

def writeIndex (n j : Nat) := stage n+4+7*j+6
def rest (n j : Nat) := data (n-(j+1))++(mark++data j)

theorem everyCopy (j : Nat) (l : j<n) :
    let i := writeIndex n j
    let c := sender n false
    let v := rest n j
    let t := strobe n false i
    stage n+3<i ∧ i<count n ∧
    parse c 18 (c.row t) i (true::v)=true ∧
    Contains c (c.row t) ∧
    (∀d,Move c shape (c.row t) d ↔ d=Queue.Binary.cost program i true v) ∧
    t+Queue.Binary.cost program i true v=strobe n false (i+1) ∧
    parse c 18 (c.row (strobe n false (i+1))) (i+1) (v++cell)=true := by
  let i := writeIndex n j
  let v := rest n j
  have l₁ : stage n+3<i := by unfold i writeIndex;omega
  have l₂ : i<count n := by unfold i writeIndex count pass;omega
  have g : current n false i=cfg 0 (true::v) := (nextCopy n j l).1
  have f : current n false (i+1)=cfg 1 (v++cell) := (nextCopy n j l).2
  obtain ⟨s,u,k,_,mv,d,_⟩ := advance n false i (lives _ _ _ (Or.inr (by omega)))
  have y := (advance n false (i+1) (lives _ _ _ (Or.inr (by omega)))).2.1
  rw [g] at u
  rw [f] at y
  have h : Move (sender n false) shape ((sender n false).row (strobe n false i))
      (Queue.Binary.cost program i true v) := by
    refine ⟨i,true,v,u,?_⟩
    rw [←show Queue.Fast.shape program=shape by decide]
    exact (Queue.Binary.duration _ (literalTable n false) ..).symm
  have e := (mv _).mp h
  rw [←e] at d mv
  refine ⟨l₁,l₂,u,(decoded s).2.mp ?_,mv,d,y⟩
  rw [g]
  refine ⟨true::data (n-(j+1)),data j,?_⟩
  simp [cfg,v,rest,List.append_assoc]

theorem drained :
    let c := sender n false
    let i := stop n+2
    Queue.Binary.State c (current n false i) (strobe n false i) ∧
    parse c 18 (c.row (strobe n false i)) i []=true := by
  obtain ⟨p,e,l⟩ := Queue.Binary.reaches (c:=sender n false) rfl
    (show live program (input n false) (stop n+2) from notYet n)
  refine ⟨⟨_,p,e,l⟩,?_⟩
  rw [show (Queue.Fast.raw program).length=18 by decide] at l
  exact (Queue.Binary.parsed _ e l ..).mpr ⟨rfl,by rw [←current,empty];rfl⟩

end Rule30.Copper.Flag
