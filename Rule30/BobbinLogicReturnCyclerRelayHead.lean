import Rule30.BobbinLogicReturnCyclerRelayDispatch

/-! A counter-selected mode with unbounded running time. One mode
holds its operand; the other increments it forever. The binary body
contains adjacent highs on infinitely many sweeps exactly in the
increment mode. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open Action (rep)
open Drift (Sends)
open Reel (ticks)
open HiddenTile.Ivy.Fifo (line Word)
set_option Elab.async false
set_option maxRecDepth 15000

def cursor (b : Bool) : Digit := if b then 4 else 0
def writer (b : Bool) : State := ⟨1, Drift.convert [1] [cursor b] [2]⟩
def code (m : Nat) : ArrayCode := .more (fun _ => []) m (.last writer)

def seed (k n m : Nat) := tape k n (code m)
def launch (k : Nat) := 6*k+42
def rod (p x : Digit) (m : Nat) (d : Digit) := State.mk p (ticks x m++[d])

theorem write (m : Nat) (b : Bool) :
    turn (target b (code m))=rod (cursor b) 1 m 2 := by
  have e : Sends [1] [0] [1] [1] := ⟨rfl,rfl⟩
  have h := (Reel.copies e m).join (Drift.realizes [1] [cursor b] [2] rfl)
  have s := Scale.closes (p:=1) (q:=cursor b) (i:=[1])
    (a:=ticks 0 m++Drift.convert [1] [cursor b] [2]) (by rw [h.1];rfl)
  rw [h.2] at s
  exact s

variable {k n : Nat} {b : Bool}

theorem issued (h : Hits k n b) (m t : Nat) :
    let w := seed k n m
    Fifo.read w (stamp w (launch k+t))=turns (rod (cursor b) 1 m 2) t := by
  dsimp only
  rw [Fifo.exact,seed,tape,Energy.install,turns.add,show launch k=time k+1 from rfl,
      turns,selected h,write]

theorem tick {p x y : Digit} (c : Sends [p] [x] [p] [y]) (m : Nat) (d : Digit) :
    turn (rod p x m d)=pre (ticks y m) (send p [d]) := by
  have a := Scale.closes (p:=p) (q:=p) (i:=[p]) (a:=ticks x m)
    (by rw [(Reel.copies c m).1];rfl)
  rw [(Reel.copies c m).2] at a
  change send p (ticks x m)=⟨p,ticks y m⟩ at a
  rw [turn,rod,send.append,a]

theorem moving (m j : Nat) :
    turns (rod 4 1 m 2) (3*j)=rod 4 1 (m+j) 2 := by
  have u : Sends [4] [1] [4] [1] := ⟨rfl,rfl⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,turns.add,ih]
    change turn (turn (turn (rod _ _ _ _)))=_
    rw [tick u]
    change turn (turn (rod 4 1 (m+j) 0))=_
    rw [tick u]
    change turn (rod 4 1 (m+j) 4)=_
    rw [tick u,rod,←Nat.add_assoc,Reel.ticks_add 1 (m+j) 1,List.append_assoc]
    rfl

theorem quiet (m t : Nat) :
    turns (rod 0 1 m 2) t=rod 0 1 m 2 ∨ turns (rod 0 1 m 2) t=rod 0 2 m 1 := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [turns]
    rcases ih with x|x
    · rw [x,tick (show Sends [0] [1] [0] [2] from ⟨rfl,rfl⟩)]
      exact .inr rfl
    · rw [x,tick (show Sends [0] [2] [0] [1] from ⟨rfl,rfl⟩)]
      exact .inl rfl

theorem nextRow (h : Hits k n b) (m t : Nat) :
    let w := seed k n m
    line source w (stamp w (launch k+t+1)) =
      children (turns (rod (cursor b) 1 m 2) t).ones := by
  dsimp only
  rw [stamp,produced,issued h]

def body (x : Digit) (m : Nat) (d : Digit) :=
    children (ticks x m) ++ birth d

theorem image (p x : Digit) (m : Nat) (d : Digit) :
    children (rod p x m d).ones=body x m d := by
  rw [rod,body,children,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem rowMoving (h : Hits k n true) (m j : Nat) :
    let w := seed k n m
    line source w (stamp w (launch k+(3*j+2)+1))=body 1 (m+j) 4 := by
  dsimp only
  rw [nextRow h,turns.add]
  have u : Sends [4] [1] [4] [1] := ⟨rfl,rfl⟩
  change children (turn (turn (turns (rod 4 1 m 2) (3*j)))).ones=_
  rw [moving,tick u]
  change children (turn (rod 4 1 (m+j) 0)).ones=_
  rw [tick u]
  exact image 4 1 (m+j) 4

theorem rowQuiet (h : Hits k n false) (m t : Nat) :
    let w := seed k n m
    let a := line source w (stamp w (launch k+t+1))
    a=body 1 m 2 ∨ a=body 2 m 1 := by
  dsimp only
  rw [nextRow h,show cursor false=0 from rfl]
  rcases quiet m t with g|g <;> rw [g,image]
  · exact .inl rfl
  · exact .inr rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
