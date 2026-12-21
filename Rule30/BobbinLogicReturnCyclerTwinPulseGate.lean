import Rule30.BobbinLogicReturnCyclerTwinPulseBody

/-! The rule selected by the first count can open a five-way
dispatch by the second. In the open branch the entire receiving
bank disappears before the body resumes at its selected phase. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
open Action (rep)
open HiddenTile.Ivy.Fifo (Word line table)
set_option Elab.async false

def resumed (k n t : Nat) := start k n t+k

theorem releases {n t : Nat} (k : Nat) (h : quiet n t) (b : reply n t=2) :
    phase (resumed k n t)=(body n t).write+phase k ∧
    line source (sourceWord k n) (resumed k n t)=children (body n t).ones := by
  have r (k : Nat) : children (rep [(2:Digit)+1] k)=List.replicate k false := by
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (List.cons false) ih
  have f : line source (sourceWord k n) (start k n t)=
      List.replicate k false++children (body n t).ones := by
    rw [start,stamp,produced,returnPath k h,pre,b,children,List.flatMap_append,←children,r]
    rfl
  have z (p : Digit) (j : Nat) : (scan p (List.replicate j false)).ones=[] := by
    induction j generalizing p with
    | zero => rfl
    | succ j ih => exact ih _
  have g := sweep f
  rw [List.length_replicate,z,show children []=[] by rfl,List.append_nil] at g
  refine ⟨?_,g⟩
  have u : phase (start k n t)=(body n t).write := by
    rw [start,stamp,←scan.write,←Fifo.read,returnPath k h];rfl
  rw [resumed,←u]
  exact Fin.ext (Nat.add_mod ..)

theorem same {n t k j : Nat} (h : quiet n t) (b : reply n t=2) (e : phase k=phase j)
    (s : Nat) :
    phase (resumed k n t+s)=phase (resumed j n t+s) ∧
      line source (sourceWord k n) (resumed k n t+s)=line source (sourceWord j n) (resumed j n t+s) := by
  induction s with
  | zero =>
    obtain ⟨p,u⟩ := releases k h b
    obtain ⟨q,v⟩ := releases j h b
    exact ⟨p.trans ((congrArg (fun x => (body n t).write+x) e).trans q.symm),u.trans v.symm⟩
  | succ s ih =>
    have f : table source (resumed k n t+s)=table source (resumed j n t+s) :=
      congrArg birth ih.1
    rw [Nat.add_succ (resumed k n t),Nat.add_succ (resumed j n t),phase.add,phase.add,
        HiddenTile.Ivy.Fifo.tick,HiddenTile.Ivy.Fifo.tick,ih.1,ih.2,f]
    exact ⟨rfl,rfl⟩

theorem enabled {n t : Nat} (h : 0<n) (a : quiet n t) (b : reply n t=2) (k j : Nat) :
    phase (position k n t)=phase (position j n t) ↔ phase k=phase j := by
  rw [ruleAt k h a,ruleAt j h a,selected,selected,if_pos b,if_pos b]
  exact (show ∀p q r : Digit,p+q=p+r ↔ q=r by decide) _ _ _

theorem disabled {n t : Nat} (h : 0<n) (a : quiet n t) (b : reply n t≠2) (k j : Nat) :
    phase (position k n t)=phase (position j n t) := by
  rw [ruleAt k h a,ruleAt j h a,selected,selected,if_neg b,if_neg b]

theorem tableAt {t : Nat} (k m : Nat) (h : 0<m) :
    let n := width t*m
    let d := phase m*delta (profile t).labels
    (∀i<k,calls (sourceWord k n) t i (2+d)) ∧
      phase (position k n t)=baseRule n t+(if d=1 then phase k else 0) := by
  have a := (test (width t*m) t).mpr (Nat.dvd_mul_right ..)
  have u : 0<width t*m := Nat.mul_pos (Nat.pow_pos (by decide)) h
  dsimp only
  constructor
  · have v : 2+phase m*delta (profile t).labels=phaseOut t m+1 :=
      (show ∀d : Digit,2+d=1+d+1 by decide) _
    rw [v]; exact fun _ i => issued i t m
  simp only [ruleAt k u a,selected,command,phaseOut,
    (show ∀d : Digit,1+d=2 ↔ d=1 by decide)]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse
