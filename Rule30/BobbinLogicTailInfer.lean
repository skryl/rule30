import Rule30.BobbinLogicReturnCallsAgesDirectForm

/-! Infer a *free* passive history from a proposed terminal control.
Multiplication of the passive register must return exactly the same
history. The control itself need only return after normalization, and
may emit any specified part of the new low digit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Infer
open Action (below)
open Drift (Sends)
open Ages.Fold (SendsTo Same image root spell)
set_option Elab.async false
set_option maxRecDepth 12000

/-- The inverse action reads one output phase at a time. -/
def undo (w : Tape) : Tape → Tape
  | [] => []
  | q::s =>
    let p := q-(send 0 w).write
    p::undo (send p w).ones s

theorem solve (w s : Tape) : Action.act w (undo w s)=s := by
  induction s generalizing w with
  | nil => rfl
  | cons q s ih =>
    rw [undo,Action.act,ih,Action.translate]
    rw [show ∀p d : Digit,p-d+d=p by decide]

theorem unique (w s : Tape) : undo w (Action.act w s)=s := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih =>
    rw [Action.act,undo,Action.translate,show ∀p d : Digit,p+d-d=p by decide,ih]

theorem recover {a b : Tape} {p : Digit} (g : send p a=send p b) : Same a b := by
  have u := congrArg State.write g
  rw [Action.translate,Action.translate b] at u
  apply Ages.Fold.state
  · exact (show ∀i j k : Digit,i+j=i+k → j=k by decide) _ _ _ u
  change Branch.sec a 0=Branch.sec b 0
  rw [←show (0-p)+p=0 from (show ∀i : Digit,(0-i)+i=0 by decide) p,Normal.add,Normal.add b]
  exact congrArg (fun w : State => Normal.move (0-p) w.ones) g

theorem copies (p : Digit) (k : Nat) :
    send p (Reel.ticks 2 k)=⟨p,Reel.ticks (p+1) k⟩ := by
  have z : Sends [p] [2] [p] [p+1] := by unfold Sends;decide +revert
  obtain ⟨a,b⟩ := Reel.copies z k
  exact Ages.Fold.state (List.cons.inj a).1 b

structure Exit where
  first : Digit
  rest : Tape
  extra : Nat

def power (s : Tape) := Sends s [2] s (Reel.ticks 2 5)

def Returns (e : Exit) (u : Tape) :=
  ∃p t, power (p::t) ∧ SendsTo (p::t) u (e.first::e.rest) (Reel.ticks 2 e.extra ++ u)

/-- Read the terminal word at the unique entered cursor, then work
back from the required exit. Neither the middle control nor a chosen
multiplier path occurs in the test. -/
def accepts (e : Exit) (r : Digit) (v : Tape) :=
  let p := e.first-r
  let w := Normal.move p v
  let t := undo w e.rest
  power (p::t) ∧ send p (below w t)=⟨e.first,Reel.ticks (p+1) e.extra ++ w⟩

instance (e : Exit) (r : Digit) (v : Tape) : Decidable (accepts e r v) := by
  unfold accepts power Sends
  infer_instance

theorem rotated (e : Exit) (u : Tape) : Returns e u ↔ accepts e (root u) (image u) := by
  let p := e.first-root u
  let w := Normal.move p (image u)
  have a : send p u=⟨e.first,w⟩ := by
    rw [Ages.Fold.translate,show p+root u=e.first from
      (show ∀i j : Digit,i-j+j=i by decide) e.first (root u)]
  have g : send p (Reel.ticks 2 e.extra ++ u)=⟨e.first,Reel.ticks (p+1) e.extra ++ w⟩ := by
    rw [send.append,copies]
    change pre _ (send p u)=_
    rw [a];rfl
  change _ ↔ power (p::undo w e.rest) ∧
    send p (below w (undo w e.rest))=⟨e.first,Reel.ticks (p+1) e.extra ++ w⟩
  constructor
  · rintro ⟨q,t,h,b,c⟩
    have eq : q=p := by
      have r := (List.cons.inj b).1
      rw [Ages.Fold.translate] at r
      exact (show ∀i j k : Digit,i+j=k → i=k-j by decide) _ _ _ r
    subst q
    rw [Action.act,a] at b
    rw [below,a] at c
    have z : undo w e.rest=t := by rw [←(List.cons.inj b).2];exact unique _ _
    rw [z]
    exact ⟨h,(c.every p).trans g⟩
  rintro ⟨h,b⟩
  refine ⟨p,undo w e.rest,h,?_,?_⟩
  · rw [Action.act,a];exact congrArg (List.cons _) (solve _ _)
  rw [below,a]
  exact recover (b.trans g.symm)

abbrev tests (e : Bool → Exit) (r : Digit) (v : Tape) := ∀b, accepts (e b) r v

def check (e : Bool → Exit) (r : Digit) (v : Tape) := decide (tests e r v)

theorem complete (e : Bool → Exit) :
    (∃u,∀b, Returns (e b) u) ↔ ∃r v,check e r v=true := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨root u,image u,decide_eq_true ?_⟩
    exact fun b => (rotated _ _).mp (h b)
  rintro ⟨r,v,h⟩
  have a : tests e r v := of_decide_eq_true h
  refine ⟨spell r v,fun b => (rotated _ _).mpr ?_⟩
  rw [root,image,Ages.Fold.spells]
  exact a b

def echoExit (b : Bool) : Exit :=
  ⟨if b then 4 else 3, (Direct.exit (some b) 0).tail, 0⟩

theorem required {c t : Program} (g : Ages.Fold.Echoes c t) :
    check echoExit (root c.last) (image c.last)=true := by
  apply decide_eq_true
  intro b
  apply (rotated _ _).mp
  have a := Direct.push (some b) 0 1 1
  have m := (g (some b)).2
  cases b
  · exact ⟨0,(Direct.passive (some false) 0 1).tail,a,m⟩
  · exact ⟨1,(Direct.passive (some true) 0 1).tail,a,m⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Infer
