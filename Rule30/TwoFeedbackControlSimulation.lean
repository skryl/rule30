import Rule30.TwoFeedbackControlMachine

/-!
A positive, bounded number of Rule 30 ticks implements every individual
source instruction. Guards cover the intermediate ticks as well.
-/
namespace Rule30.Two.Feedback.Control.Schedule
open Recurrent Wall

variable {Q : Type} (p : Schedule Q)

private theorem finish {c : Config (PC Q)} {u : Row} (v : p.View c u) (h : stopped p.program c) :
    detector.eventually u := by
  cases v <;> try contradiction
  rename_i r q l d a f
  refine ⟨13*distance (p.trace q 0) d+2-l.val,?_⟩
  rw [← run_add,p.alarm a,decideRun]
  have e := p.length q 0
  unfold distance
  exact ⟨by omega,f⟩

abbrev Move (c : Config (PC Q)) (u : Row) :=
  ∃ t : Nat, 0<t ∧ t≤3822 ∧ p.View c (run u t) ∧ ∀ j<t, ¬detector.fires (run u j)

private theorem land {r : Row} {q : Q} {x d i : Nat} {l : Level}
    (a : Live r (p.trace q (x+1)) l d) (h : i≤(p.transfer q l).val) :
    p.Move ⟨target (p.next q) ⟨(p.transfer q l).val-i,by omega⟩,x,i⟩
      (run (board r (p.trace q (x+1)) d) (1+l.val+i)) := by
  have e := p.length q (x+1)
  by_cases z : i=(p.transfer q l).val
  · subst i
    have f : 0<(p.word q).length ∧ (p.word q).length≤7 :=
      ⟨(compiler (p.valid q)).1,(compiler (p.valid q)).2.1⟩
    let k := 1+l.val+(p.transfer q l).val
    have s : k<546*(p.word q).length := by unfold k;omega
    refine ⟨546*(p.word q).length-k,by omega,by omega,?_,fun j u => ?_⟩
    · rw [← run_add,show 1+l.val+(p.transfer q l).val+(546*(p.word q).length-k)=
          546*(p.word q).length by unfold k at *;omega,(p.transition a).2,target,
          if_pos (by apply Fin.ext;simp)]
      exact .launch (p.transition a).1
    rw [← run_add]
    apply p.quiet a
    rw [trace,List.length_append]
    unfold k at *
    omega
  refine ⟨1,by decide,by decide,?_,fun j u => ?_⟩
  · rw [← run_add,show 1+l.val+i+1=2+l.val+i by omega,target,if_neg (by
        intro g
        have v := congrArg Fin.val g
        simp only [Fin.val_zero] at v
        omega)]
    have t : (⟨(p.transfer q l).val-i,by omega⟩:Level)-1=
        ⟨(p.transfer q l).val-i-1,by omega⟩ := by
      have b : ∀ s : Level, s.val>0 → (s-1).val=s.val-1 := by decide
      apply Fin.ext
      exact b _ (by simp;omega)
    rw [t]
    exact .fill a (by omega)
  rw [← run_add]
  exact p.quiet a (by omega)

private theorem successor (i l : Level) (h : i.val<l.val) : (i+1).val=i.val+1 := by
  rw [Fin.val_add]
  change (i.val+1)%4=_
  omega

theorem advance {c : Config (PC Q)} {u : Row} (v : p.View c u) (active : ¬stopped p.program c) :
    p.Move (Two.step p.program c) u := by
  cases v with
  | @launch r q x l d a =>
    have e := p.length q x
    refine ⟨1,by decide,by decide,?_,fun _ j => p.quiet a (by omega)⟩
    cases x with
    | zero => exact .check a (by simp)
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .scan a (by simp)
  | @scan r q x l d i a h =>
    simp only [Two.step,program]
    by_cases z : i=l
    · subst i
      rw [Nat.sub_self,if_pos rfl]
      exact p.land a (i:=0) (by omega)
    have v : i.val<l.val := Nat.lt_of_le_of_ne h (fun e => z (Fin.ext e))
    rw [if_neg (by omega)]
    have e := p.length q (x+1)
    refine ⟨1,by decide,by decide,?_,fun _ j => ?_⟩
    · rw [← run_add,show 1+i.val+1=1+(i+1).val by rw [successor i l v];omega,
        show l.val-i.val-1=l.val-(i+1).val by rw [successor i l v];omega]
      exact .scan a (by rw [successor i l v];omega)
    rw [← run_add]
    exact p.quiet a (by omega)
  | @fill r q x l d i a h =>
    simp only [Two.step,program]
    rw [show 2+l.val+i=1+l.val+(i+1) by omega,
      show (⟨(p.transfer q l).val-i-1,by omega⟩:Level)=⟨(p.transfer q l).val-(i+1),by omega⟩ by
        apply Fin.ext
        simp
        omega]
    exact p.land a (by omega)
  | @check r q l d i a h =>
    have e := p.length q 0
    simp only [Two.step,program]
    refine ⟨1,by decide,by decide,?_,fun _ j => ?_⟩
    · rw [← run_add]
      by_cases z : i=l
      · subst i
        rw [Nat.sub_self,if_pos rfl,show 1+l.val+1=2+l.val by omega]
        split
        · exact .stop a (by assumption)
        apply View.sink
        intro t
        rw [← run_add,p.alarm a,decideRun]
        exact fun f => by apply ‹¬p.accept q l=true›;exact f.2
      have v : i.val<l.val := Nat.lt_of_le_of_ne h (fun e => z (Fin.ext e))
      rw [if_neg (by omega),show 1+i.val+1=1+(i+1).val by rw [successor i l v];omega,
        show l.val-i.val-1=l.val-(i+1).val by rw [successor i l v];omega]
      exact .check a (by rw [successor i l v];omega)
    rw [← run_add]
    exact p.quiet a (by omega)
  | @sink u y a =>
    refine ⟨1,by decide,by decide,?_,fun j _ => a j⟩
    have f : ∀ t, ¬detector.fires (run (run u 1) t) := by
      intro t
      rw [← run_add]
      exact a _
    simp only [Two.step,program]
    split <;> exact .sink f
  | stop _ _ => exact False.elim (active rfl)

def simulation : Realizes p.program detector where
  Rel := p.View
  finish := p.finish
  advance v h := by
    obtain ⟨t,a,_,b,c⟩ := p.advance v h
    exact ⟨t,a,b,c⟩

end Rule30.Two.Feedback.Control.Schedule
