import Rule30.HiddenTileHollySixteenTenTagGate

/-! Any sequence of instructions is allowed. At each third step
the machine selects one of five appendants. All the intervening
steps use the empty appendant. No command depends on the tape. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream
open Routing.Op (LeftEq)
open Ivy.Fifo (Word takeOne line)

abbrev Feed := Nat → Op
def slot (i : State) : Active := if i=9 then 3 else if i=5 then 2 else if i=1 then 1 else 0
def cmd (f : Feed) (k : Nat) := f (k/3)
def instruction (f : Feed) (k : Nat) := if k%3=2 then letter (cmd f k) else []
def turn (f : Feed) (k : Nat) (y : Row) :=
  if k%3=2 then Bank.turn (cmd f k) y else Tag.turn 0 y
def move (f : Feed) (k : Nat) (i : State) :=
  if k%3=2 then output (cmd f k) (slot i) else Cut.arrive i
def position (f : Feed) (i : State) : Nat → State
  | 0 => i
  | n+1 => move f n (position f i n)
def visits (f : Feed) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => turn f k (visits f (k+1) n)
def supply (f : Feed) (k : Nat) : Row := fun j =>
  if j<0 then visits f k ((-j).toNat/period+1) j else false
def queue (f : Feed) (i : State) (k : Nat) := tape (position f i k)

variable {x y : Row} {i : State} {j : Int} {k : Nat} {f : Feed}

theorem active (a : k%3=2) (h : allowed k i=true) : record (slot i)=i := by
  rw [allowed,if_neg (by omega),if_neg (by omega)] at h
  exact (by decide +kernel : ∀i : State,[0,1,5,9].contains i=true → record (slot i)=i) i h

theorem step (h : allowed k i=true) :
    allowed (k+1) (move f k i)=true ∧
      tape (move f k i)=takeOne (instruction f k) (tape i) := by
  by_cases a : k%3=2
  · rw [move,if_pos a,instruction,if_pos a]
    constructor
    · rw [allowed,if_pos (by omega)]
    simpa only [active a h] using performs (cmd f k) (slot i)
  have z := allowedStep _ _ h
  rw [Tag.move,if_neg a] at z
  rw [move,if_neg a,instruction,if_neg a]
  have e : Ivy.Fifo.table source k=[] := by
    change (if k%3=2 then bits "011" else [])=[]
    rw [if_neg a]
  rw [e] at z
  exact z

theorem valid (f : Feed) (i : State) (n : Nat) : allowed n (position f i n)=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact (step (f:=f) ih).1

theorem transition (f : Feed) (i : State) (n : Nat) :
    queue f i (n+1)=takeOne (instruction f n) (queue f i n) :=
  (step (f:=f) (valid f i n)).2

theorem simulates (p : CTS.Program) (a : ∀k,Ivy.Fifo.table p k=instruction f k) (i : State) (n : Nat) :
    queue f i n=line p (tape i) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [transition,ih,Ivy.Fifo.tick,a]

theorem empty (f : Feed) (i : State) (n : Nat) :
    position f i n=0 ↔ queue f i n=[] := (Tag.unique _ 0).symm

theorem bounded (f : Feed) (i : State) (n : Nat) : (queue f i n).length≤5 :=
  (by decide +kernel : ∀v : State,(tape v).length≤5) _

theorem returned (g : Present x (turn f k y) i) (h : allowed k i=true) :
    Present (run x period) y (move f k i) := by
  rw [turn] at g
  rw [move]
  split
  · rename_i a
    rw [if_pos a] at g
    have e : Present x (Bank.turn (cmd f k) y) (record (slot i)) := by rw [active a h];exact g
    exact Bank.returned e
  · rename_i a
    rw [if_neg a] at g
    exact Tag.returned g

theorem same (f : Feed) (k : Nat) (l : j<0)
    (h : ∀u,j+13263≤u → u<0 → x u=y u) : turn f k x j=turn f k y j := by
  rw [turn,turn]
  split
  · exact Bank.same _ l h
  · exact Tag.same _ l h

theorem stabilized (f : Feed) (k n m : Nat) (j : Int) (l : j<0)
    (a : -j≤13263*↑n) (b : -j≤13263*↑m) : visits f k n j=visits f k m j := by
  induction n generalizing k m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [visits,visits]
      apply same _ _ l
      intro t p q
      exact ih _ _ _ q (by omega) (by omega)

theorem installed (f : Feed) (k : Nat) : LeftEq (supply f k) (turn f k (supply f (k+1))) := by
  intro j l
  rw [supply,if_pos l,visits]
  apply same _ _ l
  intro u a b
  rw [supply,if_pos b]
  exact stabilized _ _ _ _ _ b (by unfold period;omega) (by unfold period;omega)

theorem running (g : Present x (supply f 0) i) (k : Nat) :
    Present (run x (period*k)) (supply f k) (position f i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,position]
    exact returned ⟨ih.base.trans (installed f k),ih.word⟩ (valid f i k)

theorem ready (g : Present x (supply f 0) i) (k : Nat) :
    Present (run x (period*k)) (turn f k (supply f (k+1))) (position f i k) :=
  ⟨(running g k).base.trans (installed f k),(running g k).word⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Bank.Stream
