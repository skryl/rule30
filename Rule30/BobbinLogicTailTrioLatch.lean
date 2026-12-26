import Rule30.BobbinLogicTailTrioCarry

/-! A reusable bit in two words on opposite sides of a field.
Each operation writes the new digit into both words. The previous
digit determines the first phase seen by the interior field. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

/-- False names digit 3, true names digit 1. -/
def west (old : Bool) : Tape := if old then [0] else [3,3,3,1]
def east (old : Bool) : Tape := if old then [2] else [3,3,2]
def cell (old : Bool) (u : Tape) := west old ++ u ++ east old

def finish (i : Site) : Tape :=
  if i=0 then List.replicate 73 0 ++ [4,4,3,4,4,4,1,1,4,4,4,4,1,3,4,4,4,4,4,1]
  else rest 46

def inside (i : Site) : Tape :=
  if i=0 then List.replicate 73 0 ++ [4,4,3,4,4,4,1,4,4,4,4,4,1,2,4,4,4,4,4,1]
  else rest 46

def inlet (b : Bool) := history (index b) ++ finish (index b)

def probe (b old : Bool) :=
  let h := history (index b)
  (if old then h else (if b then 4 else 3)::h.tail) ++ inside (index b)

theorem side (b old : Bool) :
    Sends (inlet b) (west old) (probe b old) (west b) ∧
    Sends (probe b old) (east old) (inlet b) (east b) := by
  constructor <;> apply Reel.sound <;> decide +revert +kernel

theorem renew (b old : Bool) {u v : Tape} (h : Sends (probe b old) u (probe b old) v) :
    Sends (inlet b) (cell old u) (inlet b) (cell b v) :=
  (((side b old).1.join h).join (side b old).2)

def steer (x y : Site → Tape) (v : Tape) :=
  rightLink ++ select (fun i => Drift.convert (x i) (y i) v) ++ leftLink

theorem direct (b : Bool) (x y : Site → Tape) (v : Tape)
    (l : (x (index b)).length = (y (index b)).length) :
    Sends (history (index b) ++ x (index b)) (steer x y v)
      (history (index b) ++ y (index b)) v := by
  obtain ⟨a,z⟩ := connect _ (admissible b)
  have m := (choose (index b) (fun i => Drift.convert (x i) (y i) v)).thenRun
    (Drift.realizes _ _ _ l)
  have h := ((z.thenRun (Sends.empty _)).join m).join (a.thenRun (Sends.empty _))
  rw [List.nil_append,List.append_nil] at h
  exact h

def base : Site → Tape := fun _ => rest 46
def enter := steer base finish []
def leave := steer finish base []

theorem bring (b : Bool) : Sends (mode b) enter (inlet b) [] :=
  direct b base finish [] (by cases b <;> decide +kernel)

theorem takeOut (b : Bool) : Sends (inlet b) leave (mode b) [] :=
  direct b finish base [] (by cases b <;> decide +kernel)

def wrapped (old : Bool) (u : Tape) := enter ++ cell old u ++ leave

theorem advance (b old : Bool) {u v : Tape}
    (h : Sends (probe b old) u (probe b old) v) :
    Sends (mode b) (wrapped old u) (mode b) (cell b v) := by
  have a := ((bring b).join (renew b old h)).join (takeOut b)
  rw [List.nil_append,List.append_nil] at a
  exact a

def load (v : Tape) := steer inside inside v

theorem loaded (b : Bool) (v : Tape) :
    Sends (probe b true) (load v) (probe b true) v :=
  direct b inside inside v rfl

def train (k : Nat) := rep [1,1,1,1,1] k
def result (old : Bool) (k : Nat) := if old then [] else rep [0,0,0,0,0] k

theorem test (old : Bool) (k : Nat) :
    Sends (probe true old) (train k) (probe true old) (result old k) := by
  have one : Sends (probe true old) [1,1,1,1,1] (probe true old)
      (if old then [] else [0,0,0,0,0]) := by
    apply Reel.sound
    decide +revert +kernel
  have h := Scale.copies one k
  cases old
  · exact h
  have r : rep [] k=[] := by
    clear h one
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  simpa only [train,result,if_true,r] using h


open HiddenTile.Ivy.Fifo (Word)

/-- The bit stored in the two flanks can be overwritten arbitrarily
many times. The interior sees both the present and preceding bits. -/
def reads (old : Bool) : Word → Tape
  | [] => []
  | b::w => probe b old ++ reads b w

def last (old : Bool) : Word → Bool
  | [] => old
  | b::w => last b w

theorem iterated (old : Bool) (w : Word) {u v : Tape}
    (h : Sends (reads old w) u (reads old w) v) :
    Sends (w.flatMap inlet) (cell old u) (w.flatMap inlet) (cell (last old w) v) := by
  induction w generalizing old u with
  | nil =>
    have e : u=v := h.2
    subst v
    exact ⟨rfl,rfl⟩
  | cons b w ih =>
    rw [reads,Sends,Action.extend,Action.below.append] at h
    have i := List.append_inj_left h.1 (Action.length _ _)
    rw [i] at h
    exact (renew b old ⟨i,rfl⟩).thenRun (ih b ⟨List.append_cancel_left h.1,h.2⟩)

def twice (v : Tape) := later 1 enter ++ wrapped true (load v) ++ later 1 leave

theorem transferred (b c : Bool) {u v : Tape}
    (h : Sends (probe c b) u (probe c b) v) :
    Sends (trace [b,c]) (twice u) (trace [b,c]) (cell c v) := by
  have e (w : Tape) : Sends (mode b) (later 1 w) (mode b) w := by
    have a := deliver 1 w [b] rfl
    rw [show trace [b]=mode b from List.append_nil _] at a
    exact a
  have t := ((e enter).join (advance b true (loaded b u))).join (e leave)
  have g := t.thenRun (advance c b h)
  rw [trace,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact g

/-- The schedule and field depend only on the payload.
The arithmetic operand supplies the control bit. -/
def startPair (u : Tape) (x : Nat) :=
  Trio.tape ((program demo 0 2).load (twice u)) x

theorem execute {b c : Bool} {u v : Tape} {x y : Nat}
    (h : Steps demo 0 x [b,c] y) (g : Sends (probe c b) u (probe c b) v) :
    read (startPair u x) (stamp (startPair u x) 200) = board (cell c v) y := by
  rw [Fifo.exact,startPair]
  have a (z : Tape) (m : Nat) : scan 0 (Trio.tape z m)=board z m := Energy.install _ _
  rw [a]
  exact works demo 0 2 h rfl (transferred b c g)

def initial (b : Bool) (j : Nat) := if b then 50*j+31 else 75*j+53

theorem sameSecond (b : Bool) (j : Nat) :
    Steps demo 0 (initial b j) [b,true] (18*j+15) := by
  have g : Steps demo 1 (30*j+21) [true] (18*j+15) := by
    rw [show 30*j+21=5*(6*j+4)+1 by omega,show 18*j+15=3*(6*j+4)+3 by omega]
    exact .step (b:=true) (x:=6*j+4) .done
  cases b
  · rw [show initial false j=5*(15*j+10)+3 by change 75*j+53=_; omega]
    rw [show 30*j+21=2*(15*j+10)+1 by omega] at g
    exact .step (b:=false) (x:=15*j+10) g
  · rw [show initial true j=5*(10*j+6)+1 by change 50*j+31=_; omega]
    rw [show 30*j+21=3*(10*j+6)+3 by omega] at g
    exact .step (b:=true) (x:=10*j+6) g

/-- Both arithmetic inputs reach 30*j+21 before the second call.
Even with that same current operand, the remembered digit controls
whether any of the 5*k interior symbols survive. -/
theorem recall (b : Bool) (j k : Nat) :
    read (startPair (train k) (initial b j))
      (stamp (startPair (train k) (initial b j)) 200) =
      board (cell true (result b k)) (18*j+15) :=
  execute (sameSecond b j) (test b k)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio.Hold.Latch
