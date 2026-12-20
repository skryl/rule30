import Rule30.BobbinLogicTailTrioGate

/-! A three-way affine call, including arbitrary outputs on each
branch. The sweep count is independent of the population size and
the low residue. The installed control is independent of both. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
open Action (rep)
open Drift (Sends convert realizes)
open Factor (Op eval clock)
set_option Elab.async false
set_option maxRecDepth 16000

abbrev Code := Site → Op

def cost (d : Code) (i : Site) :=
  (entering i).length + (clock (d i).scale).length + grow.length

def duration (d : Code) := max (cost d 0) (max (cost d 1) (cost d 2))
def pad (d : Code) (i : Site) := duration d-cost d i
def final (d : Code) (i : Site) := clock (d i).scale ++ idle (pad d i) ++ grow

def input (d : Code) (i : Site) := entering i ++ final d i
def signal (d : Code) (i : Site) := leaving i ++ final d i
def exit (d : Code) (i : Site) := (entering i).tail ++ final d i ++ [0]
def fromChoice (d : Code) (i : Site) := source i ++ final d i
def toChoice (d : Code) (i : Site) := sink i ++ final d i ++ [0]

theorem timing (d : Code) (i : Site) : (input d i).length=duration d := by
  have k : cost d i≤duration d := by
    have z : i=0 ∨ i=1 ∨ i=2 := by decide +revert
    rcases z with rfl|rfl|rfl <;> unfold duration <;> omega
  simp only [input,final,List.length_append,idle,List.length_replicate,pad]
  unfold cost at *
  omega

theorem fits (d : Code) (i : Site) : (fromChoice d i).length=(toChoice d i).length := by
  have s : (source i).length=(sink i).length+1 := by decide +revert
  simp only [fromChoice,toChoice,List.length_append,List.length_cons,List.length_nil]
  omega

theorem scaled (d : Code) (i : Site) (x : Nat) :
    Sends (input d i) (rep unit (5*x+digit i)) (signal d i) (rep unit (Factor.value (d i).scale*x)) := by
  have m := ((Factor.multiply (d i).scale).thenRun
    (Scale.copies (fixed (pad d i)) _)).thenRun (Scale.copies transfer _)
  have a := (head i).thenRun (Sends.empty (final d i))
  have k := (body i).thenRun m
  rw [Nat.add_comm,rep.add,rep.mul,rep.mul]
  exact a.join (Scale.copies k x)

def install (d : Code) (f : Site → Tape) :=
  left ++ (select fun i => convert (fromChoice d i) (toChoice d i)
      (rep unit (d i).add ++ f i)) ++ right

theorem instruction (d : Code) (f : Site → Tape) (i : Site) :
    Sends (signal d i) (install d f) (exit d i) (rep unit (d i).add ++ f i) := by
  have a := (openGate i).thenRun (Sends.empty (final d i))
  have k := (choose i fun j => convert (fromChoice d j) (toChoice d j)
    (rep unit (d j).add ++ f j)).thenRun (realizes _ _ _ (fits d i))
  have z := (closeGate i).thenRun (Sends.empty (final d i ++ [0]))
  rw [List.append_assoc] at a z
  rw [toChoice,List.append_assoc (sink i)] at k
  have h := (a.join k).join z
  simpa only [install,signal,exit,List.nil_append,List.append_nil,List.append_assoc] using h

def board (u : Tape) (n : Nat) : State := ⟨0,rep unit n ++ u⟩

theorem call (d : Code) (f : Site → Tape) (i : Site) (n : Nat) :
    turns (board (install d f) (5*n+digit i)) (duration d)=board (f i) (eval (d i) n) := by
  have h := (scaled d i n).join (instruction d f i)
  have w : 0::(entering i).tail=entering i := by clear h; decide +revert
  have e : 0::exit d i=input d i++[0] := by
    rw [exit,input,←List.cons_append,←List.cons_append,w]
  have z := Scale.closes (p:=0) (q:=0) (i:=input d i)
    (a:=(board (install d f) (5*n+digit i)).ones)
    (by change 0::Action.act _ _=_; exact (congrArg (List.cons 0) h.1).trans e)
  rw [timing] at z
  rw [eval,board,board,rep.add unit (Factor.value (d i).scale*n),List.append_assoc]
  exact z.trans (congrArg (fun s => (⟨0,s⟩ : State)) h.2)

def tape (u : Tape) (n : Nat) := Energy.literal 0 (board u n).ones

theorem binary (d : Code) (f : Site → Tape) (i : Site) (n : Nat) :
    let t := tape (install d f) (5*n+digit i)
    Fifo.read t (stamp t (duration d))=board (f i) (eval (d i) n) := by
  dsimp only
  rw [Fifo.exact]
  have g (u : Tape) (x : Nat) : scan 0 (tape u x)=board u x := Energy.install _ _
  rw [g,call]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
