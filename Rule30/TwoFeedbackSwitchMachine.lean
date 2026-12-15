import Rule30.TwoFeedbackSwitchLogic

/-!
Two-counter source for the XOR packet. Both the low Y result
and the next branch bit may depend on the incoming branch.
The source DECY occurs at the raw Y-zero tap on tick 37.
-/
namespace Rule30.Two.Feedback.Control.Switch
open Wall (detector)

abbrev Label := Branch.Label

variable {Q : Type} (p : Schedule Q)

def source (q : Q) (b : Bool) (x y : Nat) : Config (Label Q) := ⟨.test q b,x,y⟩

def dest (q : Q) (l : Level) : Label Q :=
  if positive l then .fill q (high l) else .test q (high l)

def exit (q : Q) (b z : Bool) : Label Q := if p.accept q (bits z b) then .stop else .sink

def program : Label Q → Instr (Label Q)
  | .test q b => .decX (.branch q b) (.check q b)
  | .branch q b => .decY (.above q b) (dest (p.next q) (p.transfer q (bits false b)))
  | .above q b => .decY (.fill (p.next q) b) (dest (p.next q) (p.transfer q (bits true b)))
  | .fill q b => .incY (.test q b)
  | .check q b => .decY (exit p q b true) (exit p q b false)
  | .sink => .decY .sink .sink
  | .stop => .halt

def whenAt (_ : Level) : Nat := 37

theorem at_small (l : Level) : 0<whenAt l ∧ whenAt l<38 := by decide +revert

inductive View : Config (Label Q) → Row → Prop where
  | launch {r q x h l d} (a : Live r (trace p q x h) l d) (b : legal h l) :
      View (source q (high l) x (value h l)) (board r (trace p q x h) d)
  | branch {r q x h l d} (a : Live r (trace p q (x+1) h) l d) (b : legal h l) :
      View ⟨.branch q (high l),x,value h l⟩
        (run (board r (trace p q (x+1) h) d) (whenAt l))
  | above {r q x h l d} (a : Live r (trace p q (x+1) h) l d) (b : positive l=true) :
      View ⟨.above q (high l),x,h⟩ (run (board r (trace p q (x+1) h) d) 38)
  | fill {r q x h l d} (a : Live r (trace p q (x+1) h) l d) (b : legal h l)
      (e : positive (send p q h l)=true) :
      View ⟨.fill (p.next q) (high (send p q h l)),x,h-1⟩
        (run (board r (trace p q (x+1) h) d) 39)
  | check {r q h l d} (a : Live r (trace p q 0 h) l d) (b : legal h l) :
      View ⟨.check q (high l),0,value h l⟩ (run (board r (trace p q 0 h) d) (whenAt l))
  | stop {r q h l d} (a : Live r (trace p q 0 h) l d) (b : legal h l) (e : p.accept q l=true) :
      View ⟨.stop,0,h⟩ (run (board r (trace p q 0 h) d) 38)
  | sink {u y} (a : ∀ t, ¬detector.fires (run u t)) : View ⟨.sink,0,y⟩ u

private theorem done {c : Config (Label Q)} {u : Row} (v : View p c u) (z : stopped (program p) c) :
    detector.eventually u := by
  cases v <;> try contradiction
  rename_i r q h l d a b f
  refine ⟨13*distance (trace p q 0 h) d-34,?_⟩
  rw [← run_add,alarm p a,agrees p _ b,accepts,(recover b).1]
  exact ⟨by have h := length p q 0 h;unfold distance;omega,f⟩

abbrev Move (c : Config (Label Q)) (u : Row) :=
  ∃ t : Nat, 0<t ∧ t≤6006 ∧ View p c (run u t) ∧ ∀ j<t, ¬detector.fires (run u j)

private theorem back {r : Row} {q : Q} {x h d t : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) (b : legal h l) (e : t≤39) :
    Move p (source (p.next q) (high (send p q h l)) x (value (h-1) (send p q h l)))
      (run (board r (trace p q (x+1) h) d) t) := by
  obtain ⟨f,g,_⟩ := code_ok p q h l
  refine ⟨546*(code p q h).length-t,by omega,by omega,?_,fun j v => ?_⟩
  · rw [← run_add,show t+(546*(code p q h).length-t)=
          546*(code p q h).length by omega,(transition p a).2]
    exact .launch (transition p a).1 (step_ok p q b).1
  rw [← run_add]
  apply quiet p a
  rw [trace,List.length_append]
  omega

private theorem land {r : Row} {q : Q} {x h d t : Nat} {l : Level}
    (a : Live r (trace p q (x+1) h) l d) (b : legal h l) (e : t<39) :
    Move p ⟨dest (p.next q) (send p q h l),x,h-1⟩
      (run (board r (trace p q (x+1) h) d) t) := by
  unfold dest
  split
  · have u := length p q (x+1) h
    refine ⟨39-t,by omega,by omega,?_,fun j v => ?_⟩
    · rw [← run_add,show t+(39-t)=39 by omega]
      exact .fill a b (by assumption)
    rw [← run_add]
    exact quiet p a (by omega)
  have g := back p a b (t:=t) (by omega)
  have z : positive (send p q h l)=false := Bool.eq_false_iff.mpr (by assumption)
  rw [value,z,Bool.toNat_false,Nat.add_zero] at g
  exact g

theorem advance {c : Config (Label Q)} {u : Row} (v : View p c u) (active : ¬stopped (program p) c) :
    Move p (Two.step (program p) c) u := by
  cases v with
  | @launch r q x h l d a b =>
    have e := length p q x h
    have s := at_small l
    refine ⟨whenAt l,s.1,by omega,?_,fun _ j => quiet p a (by omega)⟩
    cases x with
    | zero => exact .check a b
    | succ x =>
      simp only [Two.step,source,program,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact .branch a b
  | @branch r q x h l d a b =>
    simp only [Two.step,program]
    have s := at_small l
    obtain ⟨k,t,w⟩ := recover b
    by_cases z : value h l=0
    · rw [if_pos z,z]
      have c : h=0 := by omega
      subst h
      rw [level,z] at k
      have g := land p a b (t:=whenAt l) (by omega)
      change bits false (high l)=l at k
      rw [k]
      exact g
    rw [if_neg z,t]
    have e := length p q (x+1) h
    refine ⟨38-whenAt l,by omega,by omega,?_,fun j v => ?_⟩
    · rw [← run_add,show whenAt l+(38-whenAt l)=38 by omega]
      exact .above a (by simpa [z] using w)
    rw [← run_add]
    exact quiet p a (by omega)
  | @above r q x h l d a b =>
    simp only [Two.step,program]
    have g := land p a (Or.inr b) (t:=38) (by decide)
    by_cases z : h=0
    · rw [if_pos z]
      have f := unpack l
      rw [b] at f
      rw [f]
      subst h
      exact g
    rw [if_neg z]
    rw [send,if_neg z,top_id (Or.inr b) z,dest,if_pos b] at g
    exact g
  | @fill r q x h l d a b e =>
    simp only [Two.step,program]
    have g := back p a b (t:=39) (by decide)
    rw [value,e,Bool.toNat_true] at g
    exact g
  | @check r q h l d a b =>
    have u := length p q 0 h
    have s := at_small l
    simp only [Two.step,program]
    refine ⟨38-whenAt l,by omega,by omega,?_,fun j v => ?_⟩
    · rw [← run_add,show whenAt l+(38-whenAt l)=38 by omega]
      have g : View p ⟨exit p q (high l) (positive l),0,h⟩ (run (board r (trace p q 0 h) d) 38) := by
        rw [exit,unpack]
        split
        · exact .stop a b (by assumption)
        apply View.sink
        intro t
        rw [← run_add,alarm p a,agrees p _ b,accepts,(recover b).1]
        exact fun f => by apply ‹¬p.accept q l=true›;exact f.2
      obtain ⟨_,t,w⟩ := recover b
      by_cases z : value h l=0
      · rw [if_pos z,z]
        have f : positive l=false := by simpa [z] using w
        have c : h=0 := by omega
        subst h
        rw [f] at g
        exact g
      rw [if_neg z,t]
      rw [show positive l=true by simpa [z] using w] at g
      exact g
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

end Rule30.Two.Feedback.Control.Switch
