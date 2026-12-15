import Rule30.TwoFeedbackBoundaryMachine

/-!
Uniform simulation of all source instructions. The largest block
consists of four initial rotation slots and a seven-slot transfer.
-/
namespace Rule30.Two.Feedback.Control.Boundary
open Recurrent Wall

variable {Q : Type} (p : Schedule Q)

private theorem done {c : Config (PC Q)} {u : Row} (v : View p c u) (z : stopped (program p) c) :
    detector.eventually u := by
  cases v <;> try contradiction
  rename_i r q h l d a b f
  refine ⟨13*distance (trace p q 0 h) d+2-l.val,?_⟩
  rw [← run_add,alarm p a,agrees p _ b,accepts,(cap_value b).1]
  have e := length p q 0 h
  unfold distance
  exact ⟨by omega,f⟩

abbrev Move (c : Config (PC Q)) (u : Row) :=
  ∃ t : Nat, 0<t ∧ t≤6006 ∧ View p c (run u t) ∧ ∀ j<t, ¬detector.fires (run u j)

private theorem land {r : Row} {q : Q} {x h d i : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) (b : legal h l) (e : i≤(send p q h l).val) :
    Move p ⟨target (p.next q) ⟨(send p q h l).val-i,by omega⟩,x,h-1+i⟩
      (run (board r (trace p q (x+1) h) d) (1+l.val+i)) := by
  have u := length p q (x+1) h
  by_cases z : i=(send p q h l).val
  · subst i
    obtain ⟨f,g,_⟩ := code_ok p q h l
    let k := 1+l.val+(send p q h l).val
    have s : k<546*(code p q h).length := by unfold k;omega
    refine ⟨546*(code p q h).length-k,by omega,by omega,?_,fun j v => ?_⟩
    · rw [← run_add,show 1+l.val+(send p q h l).val+(546*(code p q h).length-k)=
          546*(code p q h).length by unfold k at *;omega,(transition p a).2,target,
          if_pos (by apply Fin.ext;simp)]
      exact .launch (transition p a).1 (transfer p q b).1
    rw [← run_add]
    apply quiet p a
    rw [trace,List.length_append]
    unfold k at *
    omega
  refine ⟨1,by decide,by decide,?_,fun j v => ?_⟩
  · rw [← run_add,show 1+l.val+i+1=2+l.val+i by omega,target,if_neg (by
        intro g
        have v := congrArg Fin.val g
        simp only [Fin.val_zero] at v
        omega)]
    have t : (⟨(send p q h l).val-i,by omega⟩:Level)-1=
        ⟨(send p q h l).val-i-1,by omega⟩ := by
      have g : ∀ s : Level, s.val>0 → (s-1).val=s.val-1 := by decide
      apply Fin.ext
      exact g _ (by simp;omega)
    rw [t]
    exact .fill a b (by omega)
  rw [← run_add]
  exact quiet p a (by omega)

private theorem successor (i l : Level) (h : i.val<l.val) : (i+1).val=i.val+1 := by
  rw [Fin.val_add]
  change (i.val+1)%4=_
  omega

private theorem check_end {r : Row} {q : Q} {h d : Nat} {l : Level}
    (a : Live r (trace p q 0 h) l d) (b : legal h l) :
    View p ⟨exit p q l,0,h-1⟩ (run (board r (trace p q 0 h) d) (2+l.val)) := by
  unfold exit
  split
  · exact .stop a b (by assumption)
  apply View.sink
  intro t
  rw [← run_add,alarm p a,agrees p _ b,accepts,(cap_value b).1]
  exact fun f => by apply ‹¬p.accept q l=true›;exact f.2

theorem advance {c : Config (PC Q)} {u : Row} (v : View p c u) (active : ¬stopped (program p) c) :
    Move p (Two.step (program p) c) u := by
  cases v with
  | @launch r q x h l d a b =>
    have e := length p q x h
    refine ⟨1,by decide,by decide,?_,fun _ j => quiet p a (by omega)⟩
    cases x with
    | zero => exact .check a b (by simp)
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .scan a b (by simp)
  | @scan r q x h l d i a b e =>
    simp only [Two.step,program]
    by_cases z : i=l
    · subst i
      have f := land p a b (i:=0) (by omega)
      rw [show value h l-l.val=h by unfold value;omega]
      cases h with
      | zero =>
        rw [if_pos rfl]
        exact f
      | succ h =>
        obtain rfl := b.resolve_left (by omega)
        rw [if_neg (by omega),if_pos rfl]
        simpa only [send,if_neg (Nat.succ_ne_zero _)] using f
    have w : i.val<l.val := Nat.lt_of_le_of_ne e (fun g => z (Fin.ext g))
    rw [if_neg (by unfold value;omega),if_neg (by intro g;subst i;omega)]
    have s := length p q (x+1) h
    refine ⟨1,by decide,by decide,?_,fun _ j => ?_⟩
    · rw [← run_add,show 1+i.val+1=1+(i+1).val by rw [successor i l w];omega,
        show value h l-i.val-1=value h l-(i+1).val by rw [successor i l w];omega]
      exact .scan a b (by rw [successor i l w];omega)
    rw [← run_add]
    exact quiet p a (by omega)
  | @fill r q x h l d i a b e =>
    simp only [Two.step,program]
    rw [show 2+l.val+i=1+l.val+(i+1) by omega,
      show (⟨(send p q h l).val-i-1,by omega⟩:Level)=⟨(send p q h l).val-(i+1),by omega⟩ by
        apply Fin.ext
        simp
        omega]
    exact land p a b (i:=i+1) (by omega)
  | @check r q h l d i a b e =>
    have s := length p q 0 h
    simp only [Two.step,program]
    refine ⟨1,by decide,by decide,?_,fun _ j => ?_⟩
    · rw [← run_add]
      by_cases z : i=l
      · subst i
        rw [show value h l-l.val=h by unfold value;omega,show 1+l.val+1=2+l.val by omega]
        cases h with
        | zero => rw [if_pos rfl];exact check_end p a b
        | succ h =>
          obtain rfl := b.resolve_left (by omega)
          rw [if_neg (by omega),if_pos rfl]
          exact check_end p a b
      have w : i.val<l.val := Nat.lt_of_le_of_ne e (fun g => z (Fin.ext g))
      rw [if_neg (by unfold value;omega),if_neg (by intro g;subst i;omega),
        show 1+i.val+1=1+(i+1).val by rw [successor i l w];omega,
        show value h l-i.val-1=value h l-(i+1).val by rw [successor i l w];omega]
      exact .check a b (by rw [successor i l w];omega)
    rw [← run_add]
    exact quiet p a (by omega)
  | @sink u y a =>
    refine ⟨1,by decide,by decide,?_,fun j _ => a j⟩
    have f : ∀ t, ¬detector.fires (run (run u 1) t) := by
      intro t
      rw [← run_add]
      exact a _
    simp only [Two.step,program]
    split <;> exact .sink f
  | stop _ _ _ => exact False.elim (active rfl)

def simulation : Realizes (program p) detector where
  Rel := View p
  finish := done p
  advance v h := by
    obtain ⟨t,a,_,b,c⟩ := advance p v h
    exact ⟨t,a,b,c⟩

end Rule30.Two.Feedback.Control.Boundary
