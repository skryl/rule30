import Rule30.CopperFlagSource

/-! Each of n generated seven-bit blocks is read and reappended behind
the new 0110. The mark survives unboundedly many later writes. -/
namespace Rule30.Copper.Flag
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat)

theorem splitData (j : Nat) (l : j≤n) : data n=data j++data (n-j) := by
  induction j with
  | zero => rw [Nat.sub_zero];rfl
  | succ j ih =>
    rw [ih (by omega),show n-j=n-(j+1)+1 by omega,data,data,data,
      rep,←List.append_assoc,snoc,data]

theorem progress (j : Nat) (l : j≤n) :
    current n false (stage n+4+7*j)=cfg 1 (data (n-j)++mark++data j) := by
  rw [current,state,plus]
  change iterateSource CTS.next (current n false (stage n+4)) _=_
  rw [rewrite,splitData n j l,List.append_assoc]
  exact consume 1 cell cell copied j _

theorem nextCopy (j : Nat) (l : j<n) :
    let i := stage n+4+7*j+6
    let tail := mark++data j
    let ahead := data (n-(j+1))
    current n false i=cfg 0 (true::(ahead++tail)) ∧
    current n false (i+1)=cfg 1 ((ahead++tail)++cell) := by
  have h : current n false (stage n+4+7*j+6)=
      cfg 0 (true::(data (n-(j+1))++(mark++data j))) := by
    rw [current,state,plus]
    change iterateSource CTS.next (current n false (stage n+4+7*j)) _=_
    rw [progress _ _ (by omega),show n-j=n-(j+1)+1 by omega]
    simp [data,rep,cell,iterateSource,cfg,CTS.next,program,List.append_assoc]
    <;> rfl
  refine ⟨h,?_⟩
  dsimp only
  rw [current,successor,←current,h]
  rfl

end Rule30.Copper.Flag
