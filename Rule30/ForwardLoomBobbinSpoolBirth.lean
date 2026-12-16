import Rule30.ForwardLoomBobbinSpoolStages

/-! Locate the high command producing the last Y of the control
word's fourth sweep. It writes the fresh zero-residue child in
front of the old right operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Spool
open HiddenTile.Ivy.Fifo (Word line tick table)
open Action (act below)

def fore : Tape := [0,3,4,3,4,0,4,0,1,3,4,0,1,0,1,3,4,0]
def past (u : Tape) := left u 3++fore
def rest (v t : Tape) := right v 3++right t 3
def issued (x : Word) (t : Nat) (r : Digit) :=
  ∃s w,t≤s ∧ s<t+(line source x t).length ∧ phase s=r ∧
    line source x s=true::w ∧ line source x (s+1)=w++birth r

theorem site {xs ys : Tape} {r : Digit} {w : Word} {t : Nat}
    (h : (scan (phase t) w).ones=xs++r::ys) :
    ∃a b,w=a++true::b ∧ (scan (phase t) a).ones=xs ∧ phase (t+a.length)=r := by
  induction w generalizing t xs with
  | nil =>
    cases xs <;> contradiction
  | cons z w ih =>
    have add (a : Word) : t+(z::a).length=t+1+a.length := by rw [List.length_cons];omega
    cases z with
    | false =>
      change (scan (phase t+1) w).ones=_ at h
      rw [←phase.add] at h
      obtain ⟨a,b,e,p,q⟩ := ih h
      exact ⟨false::a,b,by rw [e];rfl,by rw [phase.add] at p;exact p,by rwa [add]⟩
    | true =>
      change phase t::(scan (phase t+1) w).ones=_ at h
      rw [←phase.add] at h
      cases xs with
      | nil =>
        rw [List.nil_append,List.cons.injEq] at h
        exact ⟨[],w,rfl,rfl,h.1⟩
      | cons i xs =>
        rw [List.cons_append,List.cons.injEq] at h
        obtain ⟨a,b,e,p,q⟩ := ih h.2
        refine ⟨true::a,b,by rw [e];rfl,?_,by rwa [add]⟩
        change phase t::(scan (phase t+1) a).ones=_
        rw [←phase.add,p,h.1]

theorem write {xs ys : Tape} {r : Digit} {x : Word} {t : Nat}
    (h : (read x t).ones=xs++r::ys) : issued x t r := by
  obtain ⟨a,b,e,p,q⟩ := site h
  have k := sweep e
  rw [p] at k
  refine ⟨t+a.length,b++children xs,by omega,?_,q,k,?_⟩
  · rw [e,List.length_append,List.length_cons];omega
  have j : table source (t+a.length)=birth r := by
    change birth (phase _)=_
    rw [q]
  rw [tick,k,j]
  rfl

theorem endPhase (u : Tape) (a : safe false u) :
    send 4 (left u 3)=⟨4,u.flatMap (grow false)⟩ := by
  have g : act u high=high := (expanded a).1
  have h : below u high=u.flatMap (grow false) := (expanded a).2.1
  have e : high=high.take 3++[4] := rfl
  have p := congrArg (act u) e
  rw [g,Action.extend,front g] at p
  rw [e] at h
  have d : (send 4 (left u 3)).write=4 := by
    change high.take 3++[4]=high.take 3++[(send 4 (left u 3)).write] at p
    exact (List.cons.inj (List.append_cancel_left p)).1.symm
  rw [Action.below.append,below,below] at h
  exact (congrArg (fun k => State.mk k (send 4 (left u 3)).ones) d).trans
    (congrArg (State.mk 4) h)

theorem origin (u : Tape) (a : safe false u) :
    send 4 (past u)=⟨3,west u++core⟩ := by
  have z : send 4 fore=⟨3,[4,2]++core⟩ := by decide +kernel
  rw [past,send.append,endPhase u a,west,List.append_assoc]
  change pre _ (send 4 fore)=_
  rw [z];rfl

theorem preceding (u v t : Tape) :
    stage u v t 3=⟨4,past u++1::rest v t⟩ := by
  rw [stage,show left core 3=fore++[1] by decide +kernel,past,rest]
  simp only [List.append_assoc,List.singleton_append,List.cons_append,List.nil_append]

end Rule30.ForwardLoom.Bobbin.Fifo.Spool
