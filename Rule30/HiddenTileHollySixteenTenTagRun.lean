import Rule30.HiddenTileHollySixteenTenCut
import Rule30.HiddenTileHollySixteenTenPrint
import Rule30.HiddenTileHollySixteenPeriod
import Rule30.HiddenTileIvyTape

/-! One register visit implements one cyclic tag step. A single
word dictionary serves every cursor. The two western commands
repeat forever, with no access to the current register. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
open Routing.Op (LeftEq)
open Fir (view)
open Ivy.Fifo (Word takeOne line)

def bits (s : String) : Word := s.toList.map (· == '1')
def source : CTS.Program := ⟨3,by decide,fun j => if j.val=2 then bits "011" else []⟩
def tape (i : State) := bits (["","1","01","111","0","011","1011","01011","11011","11"][i.val]!)
def receiver (k : Nat) (y : Row) := if k%3=2 then Print.receiver y else Cut.receiver y
def turn (k : Nat) (y : Row) := Launch (arm 1070 (receiver k y))
def move (k : Nat) (i : State) := if k%3=2 then Print.arrive i else Cut.arrive i
def position (i : State) : Nat → State
  | 0 => i
  | n+1 => move n (position i n)
def visits (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => turn k (visits (k+1) n)
def supply (k : Nat) : Row := fun j =>
  if j<0 then visits k ((-j).toNat/period+1) j else false
def allowed (k : Nat) (i : State) : Bool :=
  if k%3=0 then true else if k%3=1 then [0,1,5,6,9].contains i else [0,1,5,9].contains i
def reaches (i : State) (n : Nat) := line source (tape i) n

variable {x y : Row} {i : State} {j : Int} {k : Nat}

theorem unique (i a : State) : tape i=tape a ↔ i=a := by decide +revert +kernel

theorem allowedStep (k : Nat) (i : State) (g : allowed k i=true) :
    allowed (k+1) (move k i)=true ∧
      tape (move k i)=takeOne (Ivy.Fifo.table source k) (tape i) := by
  have tab : ∀k : Fin 3,∀v : State,allowed k.val v=true →
      allowed (k.val+1) (move k.val v)=true ∧
        tape (move k.val v)=takeOne (Ivy.Fifo.table source k.val) (tape v) := by decide +kernel
  have e (n : Nat) : allowed (n%3)=allowed n := by
    funext a;rw [allowed,allowed,Nat.mod_mod]
  have m : move (k%3)=move k := by funext a;rw [move,move,Nat.mod_mod]
  have c : Ivy.Fifo.cursor source (k%3)=Ivy.Fifo.cursor source k := Fin.ext (Nat.mod_mod _ _)
  have a : allowed (k%3+1)=allowed (k+1) := by
    funext b;rw [allowed,allowed,show (k%3+1)%3=(k+1)%3 by omega]
  have h := tab ⟨k%3,by omega⟩ i
  change allowed (k%3) i=true → _ at h
  dsimp only at h
  rw [e,m,a,Ivy.Fifo.table,c] at h
  exact h g

theorem correct (i : State) (n : Nat) :
    allowed n (position i n)=true ∧ tape (position i n)=reaches i n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [position]
    have h := allowedStep n _ ih.1
    refine ⟨h.1,?_⟩
    rw [h.2,ih.2,reaches,reaches,Ivy.Fifo.tick]

theorem empty (i : State) (n : Nat) : position i n=0 ↔ reaches i n=[] := by
  rw [←(correct i n).2]
  exact (unique _ 0).symm

theorem launched (g : Present x (turn k y) i) :
    Launched (start x) 1070 i (receiver k y) := by
  have h := launch (y:=arm 1070 (receiver k y)) g
  exact ⟨by decide,h⟩

theorem returned (g : Present x (turn k y) i) :
    Present (run x period) y (move k i) := by
  have e := (launched g).receive
  rw [←Ten.elapsed,move]
  rw [receiver] at e
  split
  · rename_i h;rw [if_pos h] at e;exact Print.landed ⟨e.1,e.2⟩
  · rename_i h;rw [if_neg h] at e;exact Cut.landed ⟨e.1,e.2⟩

theorem same (k : Nat) (l : j<0)
    (h : ∀u,j+13263≤u → u<0 → x u=y u) :
    turn k x j=turn k y j := by
  rw [turn,turn,Launch,Launch]
  apply Home.batchSame send outgoing l
  intro w p _
  change j+19*↑(1:Nat)≤w at p
  rw [cold,cold]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro t a b
    rw [view,view]
    apply armSame 1070
    intro u c d
    have e : ∀v,u+19*↑(1:Nat)≤v → v<0 → build 18 x v=build 18 y v := by
      intro v f g;apply blockSame 18 g
      intro z r s
      exact h _ (by omega) s
    rw [receiver,receiver]
    split
    · exact Home.batchSame Print.land Print.safe d e
    · exact Home.batchSame Cut.land Cut.safe d e
  rfl

theorem stabilized (k n m : Nat) (j : Int) (l : j<0)
    (a : -j≤13263*↑n) (b : -j≤13263*↑m) : visits k n j=visits k m j := by
  induction n generalizing k m j with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [visits,visits]
      apply same _ l
      intro t p q
      exact ih _ _ _ q (by omega) (by omega)

theorem installed (k : Nat) : LeftEq (supply k) (turn k (supply (k+1))) := by
  intro j l
  rw [supply,if_pos l,visits]
  apply same _ l
  intro u a b
  rw [supply,if_pos b]
  exact stabilized _ _ _ _ b (by unfold period;omega) (by unfold period;omega)

theorem repeats (k : Nat) : supply (k+3)=supply k := by
  have v (n : Nat) : visits (k+3) n=visits k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,show k+3+1=k+1+3 by omega,ih,turn,turn,receiver,receiver,Nat.add_mod_right]
  funext j
  rw [supply,supply,v]

theorem running (g : Present x (supply 0) i) (k : Nat) :
    Present (run x (period*k)) (supply k) (position i k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,position]
    exact returned ⟨ih.base.trans (installed k),ih.word⟩

theorem ready (g : Present x (supply 0) i) (k : Nat) :
    Present (run x (period*k)) (turn k (supply (k+1))) (position i k) :=
  ⟨(running g k).base.trans (installed k),(running g k).word⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag
