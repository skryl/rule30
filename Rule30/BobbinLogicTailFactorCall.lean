import Rule30.BobbinLogicTailFactor

/-! One shared program chooses a multiplier, additive term and next
control word from a low base-five digit. Only digits 1 and 2 have
a prescribed meaning. Both branches run for the same sweep count. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
open Action (rep)
open Drift (Sends convert realizes)
open Pressure.Short (unit digit active)
set_option Elab.async false
set_option maxRecDepth 16000

structure Op where
  scale : ScaleBy
  add : Nat

abbrev Code := Bool → Op

def eval (op : Op) (n : Nat) := value op.scale*n+op.add

def cost (d : Code) (b : Bool) :=
  (Pressure.Short.start (some b)).length + (bridge b).length + (clock (d b).scale).length + 21

def duration (d : Code) := max (cost d false) (cost d true)
def pad (d : Code) (b : Bool) := duration d-cost d b
def final (d : Code) (b : Bool) := suffix (d b).scale b (pad d b)
def input (d : Code) (b : Bool) := Pressure.Short.start (some b) ++ final d b
def signal (d : Code) (b : Bool) := active (some b) ++ final d b
def leave (d : Code) (b : Bool) := (Pressure.Short.start (some b)).tail ++ final d b ++ [3]
def fromBit (d : Code) (b : Bool) := (active (some b)).drop 6 ++ final d b
def toBit (d : Code) (b : Bool) := (Pressure.Short.start (some b)).tail.drop 6 ++ final d b ++ [3]

theorem timing (d : Code) (b : Bool) : (input d b).length=duration d := by
  have k : cost d b≤duration d := by
    cases b
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _
  have g : Pressure.Short.grow.length=21 := rfl
  simp only [input,final,suffix,List.length_append,idle,List.length_replicate,g,pad]
  unfold cost at *
  omega

theorem fits (d : Code) (b : Bool) : (fromBit d b).length=(toBit d b).length := by
  have s : ((active (some b)).drop 6).length =
      ((Pressure.Short.start (some b)).tail.drop 6).length+1 := by cases b <;> rfl
  simp only [fromBit,toBit,List.length_append,List.length_cons,List.length_nil]
  omega

def install (d : Code) (f : Bool → Tape) :=
  Pressure.Short.Pair.first ++
    (Memory.pair fun b => convert (fromBit d b) (toBit d b)
      (rep unit (d b).add ++ f b)) ++ Pressure.Short.Pair.last

theorem instruction (d : Code) (f : Bool → Tape) (b : Bool) :
    Sends (signal d b) (install d f) (leave d b) (rep unit (d b).add ++ f b) := by
  have h := ((Pressure.Short.Pair.launch b).join (Memory.choose b fun a =>
      convert (fromBit d a) (toBit d a) (rep unit (d a).add ++ f a))).join
        (Pressure.Short.Pair.land b)
  rw [List.append_nil] at h
  have k := h.thenRun (realizes _ _ _ (fits d b))
  simpa only [Pressure.Short.Pair.up,Pressure.Short.Pair.down,install,signal,leave,
    fromBit,toBit,←List.append_assoc,List.take_append_drop] using k

def board (u : Tape) (n : Nat) : State := ⟨3,rep unit n ++ u⟩

theorem call (d : Code) (f : Bool → Tape) (b : Bool) (n : Nat) :
    turns (board (install d f) (5*n+digit b)) (duration d)=board (f b) (eval (d b) n) := by
  have h := (pop (d b).scale b (pad d b) n).join (instruction d f b)
  have e : 3::leave d b=input d b++[3] := by cases b <;> rfl
  have z := Scale.closes (p:=3) (q:=3) (i:=input d b)
    (a:=(board (install d f) (5*n+digit b)).ones)
    (by change 3::Action.act _ _=_; exact (congrArg (List.cons 3) h.1).trans e)
  rw [timing] at z
  rw [eval,board,board,rep.add unit (value (d b).scale*n),List.append_assoc]
  exact z.trans (congrArg (fun s => (⟨3,s⟩ : State)) h.2)

def tape (u : Tape) (n : Nat) := Energy.literal 3 (board u n).ones

theorem binary (d : Code) (f : Bool → Tape) (b : Bool) (n : Nat) :
    let t := tape (install d f) (5*n+digit b)
    Fifo.read t (stamp t (duration d))=board (f b) (eval (d b) n) := by
  dsimp only
  rw [Fifo.exact]
  have g (u : Tape) (x : Nat) : scan 0 (tape u x)=board u x := Energy.install _ _
  rw [g,call]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Factor
