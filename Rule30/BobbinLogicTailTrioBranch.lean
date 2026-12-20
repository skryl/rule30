import Rule30.BobbinLogicTailTrioCall

/-! One instruction may discard every remaining copy on a chosen
branch. A blank or a permanently live source can then be installed
independently of the unbounded quotient. This is source exhaustion. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Branch
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 16000

abbrev Code := Site → Option Factor.Op

def dropAll := jump ++ [2,0]

theorem erase : Sends dropAll [2] dropAll [] := by
  have h : Sends [2,0] (Reel.ticks 2 5) [2,0] [] := ⟨rfl,rfl⟩
  exact five.thenRun h

def factor : Option Factor.Op → Nat
  | none => 0
  | some op => Factor.value op.scale

def add : Option Factor.Op → Nat
  | none => 0
  | some op => op.add

def eval : Option Factor.Op → Nat → Nat
  | none,_ => 0
  | some op,n => Factor.eval op n

def route : Option Factor.Op → Tape
  | none => dropAll
  | some op => Factor.clock op.scale ++ grow

theorem through (o : Option Factor.Op) :
    Sends (route o) [2] (route o) (rep unit (factor o)) := by
  cases o with
  | none => exact erase
  | some op => exact (Factor.multiply _).thenRun (Scale.copies transfer _)

def cost (d : Code) (i : Site) := (entering i).length+(route (d i)).length
def duration (d : Code) := max (cost d 0) (max (cost d 1) (cost d 2))
def pad (d : Code) (i : Site) := duration d-cost d i
def finish (d : Code) (i : Site) := idle (pad d i) ++ route (d i)

def input (d : Code) (i : Site) := entering i ++ finish d i
def signal (d : Code) (i : Site) := leaving i ++ finish d i
def exit (d : Code) (i : Site) := (entering i).tail ++ finish d i ++ [0]
def preamble (d : Code) (i : Site) := source i ++ finish d i
def ending (d : Code) (i : Site) := sink i ++ finish d i ++ [0]

theorem positive (d : Code) : 0<duration d :=
  Nat.lt_of_lt_of_le (Nat.add_pos_left (show 0<(entering 0).length by decide) _)
    (Nat.le_max_left _ _)

theorem timing (d : Code) (i : Site) : (input d i).length=duration d := by
  have k : cost d i≤duration d := by
    have z : i=0 ∨ i=1 ∨ i=2 := by decide +revert
    rcases z with rfl|rfl|rfl <;> unfold duration <;> omega
  simp only [input,finish,List.length_append,idle,List.length_replicate,pad]
  unfold cost at *
  omega

theorem fits (d : Code) (i : Site) : (preamble d i).length=(ending d i).length := by
  have s : (source i).length=(sink i).length+1 := by decide +revert
  simp only [preamble,ending,List.length_append,List.length_cons,List.length_nil]
  omega

theorem population (d : Code) (i : Site) (x : Nat) :
    Sends (input d i) (rep unit (5*x+digit i)) (signal d i) (rep unit (factor (d i)*x)) := by
  have m := (fixed (pad d i)).thenRun (through (d i))
  have a := (head i).thenRun (Sends.empty (finish d i))
  have k := (body i).thenRun m
  rw [Nat.add_comm,rep.add,rep.mul,rep.mul]
  exact a.join (Scale.copies k x)

def Works (d : Code) (c : Tape) (f : Site → Tape) :=
  ∀i,Sends (signal d i) c (exit d i) (rep unit (add (d i)) ++ f i)

def install (d : Code) (f : Site → Tape) :=
  left ++ (select fun i => convert (preamble d i) (ending d i)
      (rep unit (add (d i)) ++ f i)) ++ right

theorem prepared (d : Code) (f : Site → Tape) : Works d (install d f) f := by
  intro i
  have a := (openGate i).thenRun (Sends.empty (finish d i))
  have k := (choose i fun j => convert (preamble d j) (ending d j)
    (rep unit (add (d j)) ++ f j)).thenRun (realizes _ _ _ (fits d i))
  have z := (closeGate i).thenRun (Sends.empty (finish d i ++ [0]))
  rw [List.append_assoc] at a z
  rw [ending,List.append_assoc (sink i)] at k
  have h := (a.join k).join z
  simpa only [install,signal,exit,List.nil_append,List.append_nil,List.append_assoc] using h

theorem runSite {d : Code} {c v : Tape} {i : Site}
    (g : Sends (signal d i) c (exit d i) (rep unit (add (d i)) ++ v)) (n : Nat) :
    turns (board c (5*n+digit i)) (duration d)=board v (eval (d i) n) := by
  have w : 0::(entering i).tail=entering i := by clear g; decide +revert
  have h := (population d i n).join g
  have e : 0::exit d i=input d i++[0] := by
    rw [exit,input,←List.cons_append,←List.cons_append,w]
  have z := Scale.closes (p:=0) (q:=0) (i:=input d i) (a:=(board c (5*n+digit i)).ones)
    (by change 0::Action.act _ _=_; exact (congrArg (List.cons 0) h.1).trans e)
  have q : eval (d i) n=factor (d i)*n+add (d i) := by
    cases d i with
    | none => simp [factor,eval,add]
    | some op => rfl
  rw [timing] at z
  rw [q,board,board,rep.add unit (factor (d i)*n),List.append_assoc]
  exact z.trans (congrArg (fun s => (⟨0,s⟩ : State)) h.2)

theorem run {d : Code} {c : Tape} {f : Site → Tape} (g : Works d c f)
    (i : Site) (n : Nat) :
    turns (board c (5*n+digit i)) (duration d)=board (f i) (eval (d i) n) := by
  exact runSite (d:=d) (i:=i) (g i) n

theorem binary {d : Code} {c : Tape} {f : Site → Tape} (g : Works d c f)
    (i : Site) (n : Nat) :
    let t := tape c (5*n+digit i)
    Fifo.read t (stamp t (duration d))=board (f i) (eval (d i) n) := by
  dsimp only
  rw [Fifo.exact]
  have h (u : Tape) (x : Nat) : scan 0 (tape u x)=board u x := Energy.install _ _
  rw [h,run g]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Branch
