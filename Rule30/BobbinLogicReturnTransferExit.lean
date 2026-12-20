import Rule30.BobbinLogicReturnTransferStep

/-! A fixed release word erases the counter's timer, preserves its
computed sum, and exposes a separately programmed continuation and
cursor. Every field lies on the same unedited binary source orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
open Action (act below rep)
open Drift (Sends Wait flat)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false
set_option maxRecDepth 10000

def input := 4::decode
def path : Tape := [0,1,0,3,0,1,4,3,0,2,3]

theorem start : Sends input trigger path [] := by apply Reel.sound;decide +kernel

theorem accumulated (x : Nat) :
    Sends path (block x) (decode++[3]) (Scale.unary (5*x+1)) := by
  have a : Sends path [1] path [4] := by apply Reel.sound;decide +kernel
  have b : Sends path [4] (decode++[3]) [4] := by apply Reel.sound;decide +kernel
  rw [Scale.unary,Action.rep.back]
  exact (Reel.copies a _).join b

def finish (s : State) (n : Nat) : State := ⟨s.write,Scale.unary (5*n+1)++s.ones⟩

theorem release (s : State) (x m : Nat) :
    turns (state trigger x m s) 11=finish s x := by
  have g : Sends input (state trigger x m s).ones (decode++[s.write]) (finish s x).ones :=
    (start.join (accumulated x)).join (run m s)
  have h := Scale.closes (p:=4) (q:=s.write) (i:=input)
    (a:=(state trigger x m s).ones) (by rw [g.1];rfl)
  rw [g.2] at h
  exact h

theorem result {d : Tape} {y : Nat} (h : ready d y) (x m : Nat) (s : State) :
    turns (state d x m s) (15*y+11)=finish s (x+y) := by
  rw [turns.add,transfer h,release]

def timer (y : Nat) := Drift.deposit (15*y) trigger
def load (s : State) (x y : Nat) := state (timer y) x 0 s
def literal (s : State) (x y : Nat) := Energy.literal 4 (load s x y).ones

theorem separate (s : State) (x y : Nat) :
    load s x y=⟨4,timer y++(ticks 1 (5*x)++[4])++store s⟩ := by
  have e (w : Tape) : pad 0 w=w := by
    induction w with
    | nil => rfl
    | cons i w ih => rw [pad,List.flatMap_cons,←pad,ih];rfl
  rw [load,state,e];rfl

theorem armed (y : Nat) : ready (timer y) y := Drift.deposit_ok _ _

theorem price (y : Nat) : (timer y).length≤30*((15*y+1)/2)^3+660 := by
  have h := Drift.deposit_size (15*y) trigger
  rw [show trigger.length=22 by rfl,Drift.price] at h
  unfold timer
  split at h <;> omega

theorem computed (s : State) (x y : Nat) :
    turns (load s x y) (15*y+11)=finish s (x+y) :=
  result (armed y) x 0 s

theorem installed (s : State) (x y : Nat) : scan 0 (literal s x y)=load s x y :=
  Energy.install _ _

theorem binary (s : State) (x y : Nat) :
    let w := literal s x y
    Fifo.read w (stamp w (15*y+11))=finish s (x+y) := by
  dsimp only
  rw [Fifo.exact,installed,computed]

theorem exhausted (s : State) (x y : Nat) :
    (∃i,line source (literal s x y) i=[]) ↔ drains (finish s (x+y)) := by
  rw [Fifo.halt,installed,Depth.drop _ (15*y+11),computed]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Transfer
