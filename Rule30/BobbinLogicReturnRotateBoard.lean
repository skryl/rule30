import Rule30.BobbinLogicReturnRotatePath

/-! The first control emits the next final control, and the final
control emits the next first one. The extra sweep on the first field
is only a partial sweep of the whole binary source. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open Action (rep act below)
open Drift (Sends convert realizes)
open Tail (Program)
open Tail.Trio.Branch (factor add eval)
open Pressure.Short (unit digit)
set_option Elab.async false
set_option maxRecDepth 14000

def board (c : Program) (x y : Nat) : State :=
  ⟨3,rep unit x ++ c.middle ++ rep [2] y ++ c.last⟩

def firstWord (d : Code) (b : Bool) (v : Program) :=
  rep [2] (add (d b).front) ++ v.last
def secondWord (d : Code) (b : Bool) (v : Program) :=
  rep unit (add (d b).rear) ++ v.middle

/-- Two word equations for the selected branch, independent of both
register values. In the first equation the two final phases 1 and 3
implement the partial sweep. -/
def Works (d : Code) (c : Program) (b : Bool) (v : Program) :=
  Sends (out d b ++ [1]) c.middle (mid d b ++ [3]) (firstWord d b v) ∧
  Sends (mid d b) c.last (leave d b) (secondWord d b v)

def install (d : Code) (f : Bool → Program) : Program :=
  ⟨Pressure.Short.Pair.first ++ Memory.pair fun b =>
      convert (fromBit d b ++ [1]) (passive d b ++ [3]) (firstWord d b (f b)),
    (Memory.pair fun b => convert (passive d b) (toBit d b) (secondWord d b (f b))) ++
      Pressure.Short.Pair.last⟩

theorem ready (d : Code) (f : Bool → Program) (b : Bool) :
    Works d (install d f) b (f b) := by
  obtain ⟨a,k⟩ := fits d b
  have h := (Pressure.Short.Pair.launch b).join (Memory.choose b fun z =>
      convert (fromBit d z ++ [1]) (passive d z ++ [3]) (firstWord d z (f z)))
  have j := (Memory.choose b fun z =>
      convert (passive d z) (toBit d z) (secondWord d z (f z))).join
        (Pressure.Short.Pair.land b)
  rw [List.append_nil] at j
  have x := h.thenRun (realizes _ _ _ (by rw [List.length_append,List.length_append,a];rfl))
  have y := j.thenRun (realizes _ _ _ k)
  constructor
  · simpa only [Pressure.Short.Pair.up,install,out,mid,fromBit,←List.append_assoc,
      List.take_append_drop] using x
  simpa only [Pressure.Short.Pair.down,install,mid,leave,toBit,←List.append_assoc,
    List.take_append_drop] using y

private theorem cut {a u b v : Tape} (h : Sends (a++[1]) u (b++[3]) v) :
    ∃z, Sends a u b z ∧ send 1 z=⟨3,v⟩ := by
  obtain ⟨h1,h2⟩ := h
  have len := congrArg List.length h1
  simp only [Action.length,List.length_append,List.length_cons,List.length_nil] at len
  have e : (act u a).length=b.length := by rw [Action.length];omega
  rw [Action.extend] at h1
  rw [Action.below.append] at h2
  obtain ⟨p,q⟩ := List.append_inj h1 e
  refine ⟨below u a,⟨p,rfl⟩,?_⟩
  change [(send 1 (below u a)).write]=[3] at q
  change (send 1 (below u a)).ones=v at h2
  rw [←h2,←(List.cons.inj q).1]

theorem stay (n : Nat) : send 1 (rep [2] n)=⟨1,rep [2] n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep,send.append];exact congrArg (pre [2]) ih

theorem alive (c : Program) (b : Bool) (x y : Nat) :
    (board c (5*x+digit b) y).ones≠[] := by
  rw [board,Nat.add_comm,rep.add]
  cases b <;> simp [digit,rep,unit]

theorem call {d : Code} {c v : Program} {b : Bool} (h : Works d c b v) (x y : Nat) :
    Later (board c (5*x+digit b) y)
      (board v (eval (d b).rear y) (eval (d b).front x)) := by
  obtain ⟨z,a,g⟩ := cut h.1
  have h' := (((head d b x).join a).join (tail d b y)).join h.2
  let r := rep [2] (factor (d b).front*x)
  let u := rep unit (factor (d b).rear*y)
  have e : turns (board c (5*x+digit b) y) (duration d)=
      ⟨1,(r++z)++(u++secondWord d b v)⟩ := by
    have t := Scale.closes (p:=3) (q:=1) (i:=input d b)
      (a:=rep unit (5*x+digit b) ++ c.middle ++ rep [2] y ++ c.last)
      (by change 3::act _ _=_; rw [h'.1];exact closes d b)
    rw [timing] at t
    apply t.trans
    rw [h'.2]
    simp only [r,u,List.append_assoc]
  have k : send 1 (r++z)=⟨3,r++firstWord d b v⟩ := by
    rw [send.append,stay]
    exact congrArg (pre r) g
  have m := after (alive c b x y) (positive d) e k
  have spec (o : Op) (n : Nat) : eval o n=factor o*n+add o := by
    cases o <;> simp [eval,factor,add,Tail.Factor.eval]
  simpa only [board,spec,rep.add,firstWord,secondWord,r,u,List.append_assoc] using m

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
