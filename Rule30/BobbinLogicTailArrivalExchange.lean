import Rule30.BobbinLogicTailArrival
import Rule30.BobbinLogicReturnRotateResult

/-! The two exchange controllers may be regenerated jointly.
Only the normalized whole residual needs to match the target.
Two payload tests suffice, at zero and one population units. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
open Rotate
open Action (rep below)
open Ages.Fold (Same)
open Pressure.Short (digit unit)
open Trio.Branch (factor add eval)
set_option Elab.async false
set_option maxRecDepth 16000

theorem later {a b c : State} {i : Nat} (l : 0<i) (alive : ¬Empty a 1)
    (h : Cut (turns a i) c) (e : turn c=turn b) : Ahead a b 1 where
  complete g := by
    apply (Depth.drop a i).mpr
    apply h.step.complete
    apply (Depth.drop c 1).mpr
    change drains (turn c)
    rw [e]
    exact (Depth.drop b 1).mp g
  sound k g := by
    have p : 1<k := Nat.lt_of_not_ge (fun d => alive (g.more d))
    have u := g.more (show k≤i+(1+(k-2)) by omega)
    rw [Empty,turns.add] at u
    have s := h.forward (k:=1+(k-2)) u
    rw [Empty,turns.add] at s
    refine ⟨by omega,?_⟩
    rw [Empty,show k-1=1+(k-2) by omega,turns.add,show turns b 1=turn b from rfl,←e]
    exact s

def compares (w : Tape) (a b c d : Tape) (n : Nat) :=
  Same (a++rep w n++b) (c++rep w n++d)

/-- The passive unit has zero cursor shift on every input phase. -/
theorem all {w a b c d : Tape} (h : Branch.Quiet w)
    (f : compares w a b c d 0) (g : compares w a b c d 1) (n : Nat) :
    compares w a b c d n := by
  let x (u v : Tape) : Sample.Rod :=
    ⟨(send (send 0 u).write v).write,(send 0 u).ones,
      Branch.sec w (send 0 u).write,(send (send 0 u).write v).ones⟩
  have z (u v : Tape) (k : Nat) : send 0 (u++rep w k++v)=(x u v).raw k := by
    rw [List.append_assoc,send.append,send.append,h.rep]
    have p := Branch.sec.rep h k (send 0 u).write
    unfold Branch.sec at p
    rw [p,←pre.assoc]
    rfl
  simp only [compares,Same,z] at f g ⊢
  exact Sample.Rod.extends f g n

def firstPayload (d : Code) (c : Program) (b : Bool) :=
  below c.middle (Rotate.out d b ++ [1])
def secondPayload (d : Code) (c : Program) (b : Bool) :=
  below c.last (mid d b)

def compare (d : Code) (c : Program) (b : Bool) (v : Program) :=
  compares (rep [2] (factor (d b).front)) (secondPayload d c b) (firstPayload d c b)
    (secondWord d b v) (firstWord d b v)

structure Fits (d : Code) (c : Program) (b : Bool) (v : Program) : Prop where
  first : Action.act c.middle (Rotate.out d b ++ [1])=mid d b ++ [3]
  second : Action.act c.last (mid d b)=leave d b
  zero : compare d c b v 0
  one : compare d c b v 1

variable {d : Code} {c v : Program} {b : Bool}

theorem original (h : Rotate.Works d c b v) : Fits d c b v := by
  have a (n : Nat) : compare d c b v n := by
    rw [compare,secondPayload,firstPayload,h.2.2,h.1.2]
    rfl
  exact ⟨h.1.1,h.2.1,a 0,a 1⟩

theorem bridge (h : Fits d c b v) :
    ∃z,Drift.Sends (Rotate.out d b) c.middle (mid d b) z ∧
      send 1 z=⟨3,firstPayload d c b⟩ := by
  have t := h.first
  have len := congrArg List.length t
  simp only [Action.length,List.length_append,List.length_cons,List.length_nil] at len
  have e : (Action.act c.middle (Rotate.out d b)).length=(mid d b).length :=
    by rw [Action.length];omega
  rw [Action.extend] at t
  obtain ⟨p,q⟩ := List.append_inj t e
  refine ⟨below c.middle (Rotate.out d b),⟨p,rfl⟩,?_⟩
  change [(send 1 (below c.middle (Rotate.out d b))).write]=[3] at q
  rw [firstPayload,Action.below.append,←(List.cons.inj q).1];rfl

theorem aliveOne (c : Program) (b : Bool) (x y : Nat) :
    ¬Empty (Rotate.board c (5*x+digit b) y) 1 := by
  have p : ∃n,5*x+digit b=n+1 := by cases b <;> simp [digit] <;> omega
  obtain ⟨n,e⟩ := p
  rw [e]
  change (send 3 (rep unit (n+1)++c.middle++rep [2] y++c.last)).ones≠[]
  rw [rep,List.append_assoc,List.append_assoc,List.append_assoc,send.append,pre]
  intro f
  exact (show (send 3 unit).ones≠[] by decide) (List.append_eq_nil_iff.mp f).1

theorem call (h : Fits d c b v) (x y : Nat) :
    Ahead (Rotate.board c (5*x+digit b) y)
      (Rotate.board v (eval (d b).rear y) (eval (d b).front x)) 1 := by
  obtain ⟨z,a,g⟩ := bridge h
  have r : Drift.Sends (mid d b) c.last (leave d b) (secondPayload d c b) :=
    ⟨h.second,rfl⟩
  have t := (((Rotate.head d b x).join a).join (Rotate.tail d b y)).join r
  let u := rep unit (factor (d b).rear*y)
  let w := rep [2] (factor (d b).front*x)
  have e : turns (Rotate.board c (5*x+digit b) y) (duration d)=
      ⟨1,(w++z)++(u++secondPayload d c b)⟩ := by
    have j := Scale.closes (p:=3) (q:=1) (i:=Rotate.input d b)
      (a:=rep unit (5*x+digit b) ++ c.middle ++ rep [2] y ++ c.last)
      (by change 3::Action.act _ _=_; rw [t.1];exact Rotate.closes d b)
    rw [Rotate.timing] at j
    apply j.trans
    rw [t.2]
    simp only [u,w,List.append_assoc]
  have m : send 1 (w++z)=⟨3,w++firstPayload d c b⟩ := by
    rw [send.append,Rotate.stay]
    exact congrArg (pre w) g
  have l := Cut.portion (y:=u++secondPayload d c b) m
  rw [←e] at l
  apply later (Rotate.positive d) (aliveOne c b x y) l
  have j : Branch.Quiet [2] := by unfold Branch.Quiet;decide
  have k := all (j.rep (factor (d b).front)) h.zero h.one x
  unfold compares at k
  rw [←rep.mul] at k
  have f := (Ages.Fold.Same.refl u).join k
  have spec (o : Rotate.Op) (n : Nat) : eval o n=factor o*n+add o := by
    cases o <;> simp [eval,factor,add,Factor.eval]
  simpa only [turn,Rotate.board,spec,rep.add,firstWord,secondWord,u,w,List.append_assoc]
    using f.every 3

theorem run {k : Kind} (x y : Nat) (h : Fits (Rotate.code k) c (Rotate.test x) v) :
    Ahead (Rotate.loaded c x y) (Rotate.output k v x y) 1 := by
  have e := call h (Rotate.rest x) (Rotate.count y)
  rw [←Rotate.readout] at e
  cases k <;> cases x <;>
    simpa only [Rotate.output,Rotate.loaded,Rotate.count,Rotate.rest,Rotate.test,Rotate.code,Rotate.keep,Rotate.one,Rotate.more,
      eval,Factor.eval,Factor.value,if_true,if_false,Bool.false_eq_true,
      Nat.pow_zero,Nat.pow_one,Nat.mul_one,Nat.one_mul,Nat.add_zero,Nat.succ_sub_one,
      Nat.zero_sub] using e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Arrival.Exchange
