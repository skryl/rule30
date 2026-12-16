import Rule30.HiddenTileHollySixteenTenTagQuadSource

/-! A single orbit executes every counter request. -/
namespace Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
open Routing.Op (LeftEq)
open Fir (view)

def receiver (f : Feed) (k : Nat) (y : Row) :=
  if k%5=0 then Quad.receiver (f (k/5)) y else if k%5=4 then Last.receiver y else Ten.receiver y
def turn (f : Feed) (k : Nat) (y : Row) := Launch (arm 1070 (receiver f k y))
def visits (f : Feed) (k : Nat) : Nat → Row
  | 0 => fun _ => false
  | n+1 => turn f k (visits f (k+1) n)
def supply (f : Feed) (k : Nat) : Row := fun j =>
  if j<0 then visits f k ((-j).toNat/period+1) j else false

variable {x y : Row} {i : State} {j : Int} {k : Nat} {f : Feed} {r : Active}

theorem launched (g : Present x (turn f k y) i) :
    Launched (start x) 1070 i (receiver f k y) := by
  have h := launch (y:=arm 1070 (receiver f k y)) g
  exact ⟨by decide,h⟩

theorem returned (g : Present x (turn f k y) (position f r k)) :
    Present (run x period) y (position f r (k+1)) := by
  have h := (launched g).receive
  rw [position,receiver] at h
  rw [position]
  by_cases b : k%5=4
  · rw [if_neg (by omega),if_pos b,b] at h
    rw [show (k+1)%5=0 by omega,show (k+1)/5=k/5+1 by omega,state,stage,←closes,←Ten.elapsed]
    exact Last.landed ⟨h.1,h.2⟩
  rw [show (k+1)%5=k%5+1 by omega,show (k+1)/5=k/5 by omega,←Ten.elapsed]
  by_cases u : k%5=0
  · rw [if_pos u,u,stage] at h
    rw [u,stage]
    exact Quad.landed ⟨h.1,h.2⟩
  rw [if_neg u,if_neg b] at h
  have e : ∀o : Op,∀a : Active,∀v : Fin 5,v.val≠0 →
      stage o a (v.val+1)=Ten.arrive (stage o a v.val) := by decide +kernel
  rw [e _ _ ⟨k%5,by omega⟩ u]
  exact Ten.landed ⟨h.1,h.2⟩

theorem same (f : Feed) (k : Nat) (l : j<0)
    (h : ∀u,j+13263≤u → u<0 → x u=y u) : turn f k x j=turn f k y j := by
  rw [turn,turn,receiver,receiver]
  split
  · exact Quad.same _ l h
  split
  · rw [Launch,Launch]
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
      apply Home.batchSame Last.land Last.safe d
      intro v e g
      change u+19*↑(1:Nat)≤v at e
      apply blockSame 18 g
      intro z r s
      exact h _ (by omega) s
    rfl
  exact Ten.turnSame l h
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

theorem running (g : Present x (supply f 0) (record r)) (k : Nat) :
    Present (run x (period*k)) (supply f k) (position f r k) := by
  induction k with
  | zero => exact g
  | succ k ih =>
    rw [Nat.mul_succ,run_add,position]
    exact returned ⟨ih.base.trans (installed f k),ih.word⟩

theorem ready (g : Present x (supply f 0) (record r)) (k : Nat) :
    Present (run x (period*k)) (turn f k (supply f (k+1))) (position f r k) :=
  ⟨(running g k).base.trans (installed f k),(running g k).word⟩

end Rule30.HiddenTile.Holly.Home.Sixteen.Ten.Tag.Quad.Stream
