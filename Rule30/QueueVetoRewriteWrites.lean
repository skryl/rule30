import Rule30.QueueVetoRewriteCode

/-! Every interior input symbol causes a three-bit write.
Each write is part of a genuine Binary move before the guard. -/
namespace Rule30.QueueVeto.Rewrite
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body)

variable (n : Nat) (b : Bool)

private theorem residual (w : Word) (i : Nat) (l : i≤w.length) :
    ∃ z, (state program w i).tape=w.drop i++z := by
  induction i with
  | zero => exact ⟨[],by rw [List.drop_zero,List.append_nil];rfl⟩
  | succ i ih =>
    obtain ⟨z,e⟩ := ih (by omega)
    rw [successor]
    rw [←List.getElem_cons_drop_succ_eq_drop (by omega : i<w.length)] at e
    cases j : state program w i with
    | mk q v =>
      rw [j] at e
      change v=_ at e
      rw [e,CTS.next]
      cases w[i]
      · exact ⟨z,rfl⟩
      exact ⟨z++program.rules q,by simp [List.append_assoc]⟩


private theorem packed (m : Nat) : copies twins m=List.replicate (2*m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [copies,ih,Nat.mul_succ,List.replicate_succ,List.replicate_succ];rfl

theorem high (i : Nat) (l : i<2*(n+2)) : (current b n (i+1)).tape.head?=some true := by
  obtain ⟨z,h⟩ := residual (input b n) (i+1) (by rw [length,count];omega)
  rw [current,h,input,packed,List.drop_succ_cons,
    List.drop_append_of_le_length (by simp;omega),List.drop_replicate,
    show 2*(n+2)-i=(2*(n+2)-i-1)+1 by omega,List.replicate_succ]
  rfl

theorem writes (i : Nat) (l : i<2*(n+2)) :
    let c := sender n b
    let j := i+1
    let s := current b n j
    let u := time b n j
    s.tape.head?=some true ∧
    (CTS.next s).tape=s.tape.tail++program.rules s.phase ∧
    (program.rules s.phase).length=3 ∧
    Queue.Binary.State c s u ∧ Queue.Binary.parse c 6 (c.row u) j s.tape=true ∧
    ∃ q, 0<q ∧ (∀ d,Queue.Binary.Move c [3,3] (c.row u) d ↔ d=q) ∧
      u+q=time b n (j+1) ∧ Queue.Binary.State c (CTS.next s) (u+q) := by
  have e := high n b i l
  refine ⟨e,?_,?_,advance n b (i+1) ?_⟩
  · cases j : current b n (i+1) with
    | mk p w =>
      rw [j] at e
      cases w with
      | nil => contradiction
      | cons c w =>
        change some c=some true at e
        cases e
        rfl
  · simp [program,token,space]
    split <;> rfl
  intro m h
  exact alive b n m (by unfold count;omega)

end Rule30.QueueVeto.Rewrite
