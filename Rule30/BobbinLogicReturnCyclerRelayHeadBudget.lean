import Rule30.BobbinLogicReturnCyclerRelayHeadCost

/-! The variable runs have zero launch cost. Removing them leaves
fixed budgets for the timer, for the choice and for its last sweep. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open Action (act below rep)
open Drift (Sends)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

theorem splice {s p u x y : Tape} (v : Tape) (a : act u s=p)
    (g : act x p=act y p) (b : pay p x=pay p y) :
    pay s (u++x++v)=pay s (u++y++v) := by
  rw [List.append_assoc,List.append_assoc,payJoin,payJoin _ u (y++v),
    a,payJoin,payJoin _ y,b,g]

def route (k : Nat) := rep (localPhase true) k ++ meterPhase true

theorem entrance (k : Nat) :
    Sends (request k) (guardL true) (route k) (markL true++ticks 3 k) := by
  have z : Sends (rep sourcePhase k) (guardL true) (rep (localPhase true) k)
      (guardL true++ticks 0 k) := by
    induction k with
    | zero =>
      rw [show ticks 0 0=[] from rfl,List.append_nil]
      exact ⟨rfl,rfl⟩
    | succ k ih =>
      have g := ih.thenRun ((prefixStep true).join (Reel.copies (cell true) k))
      rw [Action.rep.back,Action.rep.back]
      rw [List.append_assoc] at g
      exact g
  exact z.thenRun ((startRead true).join (Reel.copies (shift true) k))

theorem firstZero (k : Nat) :
    Sends (route k) [0] (route k) [3] ∧ pay (route k) [0]=0 := by
  induction k with
  | zero => exact ⟨shift true,rfl⟩
  | succ k ih =>
    have e : route (k+1)=localPhase true++route k := by rw [route,rep,List.append_assoc];rfl
    rw [e,payThen,(cell true).2,ih.2]
    exact ⟨(cell true).thenRun ih.1,rfl⟩

theorem idleZero (k : Nat) : pay (still k) [0]=0 := by
  induction k with
  | zero => rfl
  | succ k ih => change 0+pay (still k) [0]=0;rw [ih]

theorem first (k n m : Nat) :
    pay (request k) (layout k n (code m))=pay (request k) (layout k 0 (code 0)) := by
  have g (x : Nat) : act (data true x) (request k)=reply k :=
    ((Relay.run true k x).thenRun (transfer true (Relay.count true k x))).1
  have d : pay (request k) (data true n)=pay (request k) (data true 0) := by
    obtain ⟨z,t⟩ := firstZero k
    exact splice (guardR true) (entrance k).1
      ((Reel.copies z n).1.trans (Reel.copies z 0).1.symm)
      ((free z.1 t n).trans (free z.1 t 0).symm)
  rw [layout,layout,payJoin,payJoin _ (data true 0),g,g,d]
  congr 1
  simp only [code,prepare]
  have a := Drift.realizes (fromPhase k true) (Choice.quiet k)
    (gap true (fun _ => []) ++ left) ((fromSize k true).trans (sizeStill _).symm)
  have f := free (stays (6*k+6) 1).1 (idleZero (6*k+6))
  simp only [List.append_assoc]
  have t := splice
    (Drift.convert (Choice.quiet k) (Choice.quiet k) right++prepare k false (.last writer))
    a.1 ((stays _ m).1.trans (stays _ 0).1.symm) ((f m).trans (f 0).symm)
  simpa only [List.append_assoc,prepare] using t

theorem blank (u : Tape) : pay u []=0 := by
    induction u with
    | nil => rfl
    | cons p u ih => change 0+pay u []=0;rw [ih]

theorem skip (s : Tape) : pay s (ticks 3 5)=0 := by
  cases s with
  | nil => rfl
  | cons p s =>
    have g := (show ∀d,send d (ticks 3 5)=⟨d,[]⟩ by decide) p
    rw [pay,g]
    change 0+pay s []=0
    rw [blank]

theorem fieldPay (b : Bool) {n : Nat} (h : n%5=label b) :
    pay (flow b) (fields true n)=pay (flow b) (fields true (label b)) := by
  have all (i : Nat) :
      pay (flow b) (fields true (label b+5*i))=pay (flow b) (fields true (label b)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,←ih]
      let u := markL true++ticks 3 (label b+5*i)
      let p := act u (flow b)
      have a := excess p (by intro v; have d:=congrArg List.length v;unfold p at d;rw [Action.length] at d;contradiction)
      rw [fields,Reel.ticks_add _ _ 5,←List.append_assoc]
      have x := splice (x:=ticks 3 5) (y:=[]) (markR true) (show act u (flow b)=p from rfl)
        (a.1.trans (Action.none p).symm) ((skip p).trans (blank p).symm)
      simpa only [List.append_nil] using x
  have e := all (n/5)
  rw [←h,Nat.mod_add_div] at e
  rw [←h]
  exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
