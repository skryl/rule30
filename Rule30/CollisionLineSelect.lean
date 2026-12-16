import Rule30.CollisionLineBind
import Rule30.TritProgram

/-! One copy of each unary literal suffices. Scan ranges in
descending order. The first high lower bound fixes the reply.
Both later outcomes are absorbing under every subsequent query. -/
namespace Rule30.Collision.Tree.Ranges.Line
open Polynomial Packet TritLatch
variable {Q : Type}

def lock (b : Bool) : Fin 3 := if b then 2 else 1
def pair (moving high : Bool) : Commands :=
  if moving then [if high then 2 else 1,1] else [1,if high then 2 else 1]
def scan (n : Nat) (w : List Entry) := w.flatMap fun e => pair e.moving (lower e.x n)

theorem enter (b h : Bool) : trit.execute 0 (pair b h)=if h then lock b else 0 := by
  decide +revert +kernel

theorem keep (b c h : Bool) : trit.execute (lock b) (pair c h)=lock b := by
  decide +revert +kernel

theorem finish (b : Bool) : trit.execute (lock b) [0,1,0]=stateBit (!b) := by
  decide +revert +kernel

theorem charge (n : Nat) (e : Entry) :
    (bind n e).value=↑(contains e.x n && e.moving).toNat := by
  simp only [bind,Term.value,List.all_cons,List.all_nil,id_eq,Bool.and_true,
    contains,Bool.and_assoc,Polynomial.score]
  cases lower e.x n <;> cases upper e.x n <;> cases e.moving <;> rfl

private theorem peel (w : List Entry) (l : List Band) (c : Band)
    (h : w.map band=l++[c]) :
    ∃u e,w=u++[e] ∧ u.map band=l ∧ band e=c := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => contradiction
    | cons e w =>
      simp only [List.nil_append,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at h
      rw [h.2];exact ⟨[],e,rfl,rfl,h.1⟩
  | cons a l ih =>
    cases w with
    | nil => contradiction
    | cons z w =>
      rw [List.map_cons,List.cons_append,List.cons.injEq] at h
      obtain ⟨u,e,q,r,t⟩ := ih w h.2
      exact ⟨z::u,e,by rw [q];rfl,by rw [List.map_cons,h.1,r],t⟩

theorem selected (n a d : Nat) (w : List Entry) (h : w.map band=cover a d) :
    ∃b : Bool,(n<a → b=false) ∧ value (w.map (bind n))=↑b.toNat ∧
      trit.execute 0 (scan n w)=if a≤n then lock b else 0 := by
  induction d generalizing w a with
  | zero =>
    obtain ⟨u,e,rfl,z,l⟩ := peel w [] (a,false) h
    have r := List.map_eq_nil_iff.mp z
    subst u
    rw [band,Prod.mk.injEq] at l
    rw [List.nil_append,List.map_cons,cons,charge,
      show value ([].map (bind n))=0 by rfl,Int.add_zero,
      show scan n [e]=pair e.moving (lower e.x n) by simp [scan],enter]
    have g : upper e.x n=true := by simp [upper,l.2]
    rw [contains,g,Bool.and_true,lower,l.1]
    by_cases v : a≤n
    · exact ⟨e.moving,by omega,by simp [v]⟩
    exact ⟨false,fun _ => rfl,by simp [v]⟩
  | succ d ih =>
    rw [cover] at h
    obtain ⟨u,e,rfl,z,l⟩ := peel w _ _ h
    rw [band,Prod.mk.injEq] at l
    obtain ⟨b,p,t,r⟩ := ih (a+1) u z
    rw [List.map_append,add,t,List.map_cons,cons,charge,
      show value ([].map (bind n))=0 by rfl,Int.add_zero,
      show scan n (u++[e])=scan n u++pair e.moving (lower e.x n) by simp [scan],
      trit.execute_append,r,contains,upper,lower,l.1,l.2]
    by_cases v : a+1≤n
    · rw [if_pos v,keep]
      exact ⟨b,by omega,by simp [show ¬n≤a by omega,show a≤n by omega]⟩
    rw [if_neg v,enter,p (by omega)]
    by_cases q : a≤n
    · exact ⟨e.moving,by omega,by simp [q,show n≤a by omega]⟩
    exact ⟨false,fun _ => rfl,by simp [q]⟩

def commands (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :=
  scan n (list p k i) ++ [0,1,0]

theorem execute (p : Q → Two.Instr Q) (k : Nat) (i : Q) (n : Nat) :
    trit.execute 0 (commands p k i n)=stateBit (!running p ⟨i,n,0⟩ k) := by
  obtain ⟨d,_,g⟩ := segment p k i
  obtain ⟨b,_,h,s⟩ := selected n 0 d _ g
  have e : b=running p ⟨i,n,0⟩ k := by
    have a := h.symm.trans (answer p k i n)
    cases b <;> cases z : running p ⟨i,n,0⟩ k <;> simp_all
  rw [commands,trit.execute_append,s,if_pos (Nat.zero_le n),finish,e]

end Rule30.Collision.Tree.Ranges.Line
