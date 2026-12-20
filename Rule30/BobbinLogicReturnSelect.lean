import Rule30.BobbinLogicReturnWord

/-! Count the occurrences of the selected bit in a separately
installed word, divide off the block size, then branch on the
newly produced count. The two control decisions use one orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 8000

def filterPath (b : Bool) : Tape := [1,if b then 4 else 3]++List.replicate 27 0

def record (x : Bool) := ticks (symbol x) 5
def records (w : Word) := w.flatMap record

theorem single (b x : Bool) :
    Sends ((path filterPath).trace b) (record x) ((path filterPath).trace b)
      (ticks 0 (if b=x then 5 else 0)) := by
  apply Reel.sound
  cases b <;> cases x <;> decide +kernel

theorem gather (b : Bool) (w : Word) :
    Sends ((path filterPath).trace b) (records w) ((path filterPath).trace b)
      (ticks 0 (5*w.count b)) := by
  induction w with
  | nil => exact Sends.empty _
  | cons x w ih =>
    have e : 5*(x::w).count b=(if b=x then 5 else 0)+5*w.count b := by
      cases b <;> cases x <;> simp [List.count_cons] <;> omega
    rw [records,List.flatMap_cons,e,Reel.ticks_add]
    exact (single b x).join ih

theorem selected (a c : Banks) (b : Bool) (m : Nat) (w : Word) :
    turns (layout (route filterPath a c) (records w) (5*m+b.toNat)) 50=
      run (if b then c else a) (5*w.count b) m :=
  routed a c m (by cases b <;> rfl) (gather b w)

def query (a c : Banks) :=
  route filterPath (readLeft a a) (readLeft c c)

theorem retrieved (a c : Banks) (b : Bool) (m : Nat) (w : Word) :
    turns (layout (query a c) (records w) (5*m+b.toNat)) 100=
      run (if b then c else a) (w.count b) m := by
  rw [query,show 100=50+50 by rfl,turns.add,selected]
  cases b <;> exact leftDigit _ _ false _ _

abbrev Choices := Bool → Bool → Banks

def choose (f : Choices) (b : Bool) := readLeft (f b false) (f b true)

def start (f : Choices) (w : Word) (n : Nat) :=
  layout (query (choose f false) (choose f true)) (records w) n

theorem reread (f : Choices) (b d : Bool) (m n : Nat) (w : Word)
    (e : w.count b=5*n+d.toNat) :
    turns (start f w (5*m+b.toNat)) 150=run (f b d) n m := by
  rw [start,show 150=100+50 by rfl,turns.add,retrieved,e]
  cases b <;> cases d <;> exact leftDigit _ _ _ _ _

def input (f : Choices) (w : Word) (n : Nat) :=
  Energy.literal 0 (start f w n).ones

theorem binary (f : Choices) (b d : Bool) (m n : Nat) (w : Word)
    (e : w.count b=5*n+d.toNat) :
    let z := input f w (5*m+b.toNat)
    Fifo.read z (stamp z 150)=run (f b d) n m := by
  dsimp only
  rw [Fifo.exact,input,Energy.install]
  exact reread _ _ _ _ _ _ e

theorem halt (f : Choices) (b d : Bool) (m n : Nat) (w : Word)
    (e : w.count b=5*n+d.toNat) :
    (∃t,line source (input f w (5*m+b.toNat)) t=[]) ↔ drains (run (f b d) n m) := by
  have g := binary f b d m n w e
  dsimp only at g
  rw [Fifo.exact] at g
  rw [Fifo.halt,Depth.drop _ 150,g]

theorem counters (f : Choices) (w : Word) (b : Bool) (m j : Nat)
    (e : w.count b=count j) :
    turns (start f w (5*m+b.toNat)) 150=run (f b (decide (0<j))) (count (j-1)) m := by
  apply reread
  cases j <;> rw [e] <;> simp [count]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Stack.Memory
