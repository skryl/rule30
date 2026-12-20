import Rule30.TrackSpoolQuotientDelayCompact

/-!
Two generated head symbols appear in order along one right-moving
ray. The physical state retains their parity. Flipping just the
first head changes the first operation, the next head and the next
operation. Flipping only the second head at its later date changes
that operation independently.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Compact
open HiddenTile
open HiddenTile.Relay (put)
open Ruler (frame)

def loc (t : Nat) := (t:Int)-8
def more (e a b : Bool) := e ^^ (a ^^ b)
def cells (a b : Bool) := Digits.table (front a b)
def write (a b e : Bool) := Cascade.change (cells a b) 4 e

theorem checked : ∀a b : Bool,
    (cells a b).testBit 4=(a || b) ∧
    (cells a b).testBit 3=(a && b) ∧
    (cells a b).testBit 6=(a ^^ b) ∧
    ∀e : Bool,(Select.advance (write a b e) 1).testBit 4=(!e) ∧
      (Select.advance (write a b e) 2).testBit 4=more e a b ∧
      ∀f : Bool,(tick (Cascade.change (Select.advance (write a b e) 2) 4 f)).testBit 4=(!f) := by
  decide +kernel

theorem carry (a b : Bool) : more (a || b) a b=(a && b) := by
  cases a <;> cases b <;> rfl

variable {x : Row} {t : Nat} {a b : Bool}

theorem lanes (h : Strip x (↑t-12) 12 (cells a b)) :
    x (loc t)=(a || b) ∧ x (loc t-1)=(a && b) ∧ x (loc t+2)=(a ^^ b) := by
  obtain ⟨r,s,u,_⟩ := checked a b
  rw [show loc t=↑t-12+↑(4:Nat) by unfold loc;omega,
    show (t:Int)-12+↑(4:Nat)-1=↑t-12+↑(3:Nat) by omega,
    show (t:Int)-12+↑(4:Nat)+2=↑t-12+↑(6:Nat) by omega]
  exact ⟨(h 4 (by decide)).trans r,(h 3 (by decide)).trans s,(h 6 (by decide)).trans u⟩

def Pop (y : Row) (j : Int) (e f : Bool) :=
  y j=e ∧ run y 1 (j+1)=(!e) ∧ run y 2 (j+2)=f ∧ run y 3 (j+3)=(!f) ∧
    ∀d : Bool,run (put (run y 2) (j+2) d) 1 (j+3)=(!d)

theorem pop (h : Strip x (↑t-12) 12 (cells a b)) (e : Bool) :
    Pop (put x (loc t) e) (loc t) e (more e a b) := by
  let y := put x (loc t) e
  have w : Strip y (↑t-12) 12 (write a b e) := by
    have f := Cascade.edit h 4 e
    rw [show (t:Int)-12+↑(4:Nat)=loc t by unfold loc;omega] at f
    exact f
  obtain ⟨p,q,r⟩ := (checked a b).2.2.2 e
  have f1 := ((Select.steps w 1) 4 (by decide)).trans p
  have f2 := ((Select.steps w 2) 4 (by decide)).trans q
  rw [frame,show (t:Int)-12+↑(4:Nat)+↑(1:Nat)=loc t+1 by unfold loc;omega] at f1
  rw [frame,show (t:Int)-12+↑(4:Nat)+↑(2:Nat)=loc t+2 by unfold loc;omega] at f2
  have g (d : Bool) : run (put (run y 2) (loc t+2) d) 1 (loc t+3)=(!d) := by
    have v : Strip (run y 2) (↑t-10) 8 (Select.advance (write a b e) 2) := by
      intro i l
      have a1 := (Select.steps w 2) i l
      rwa [frame,show (t:Int)-12+↑i+↑(2:Nat)=↑t-10+↑i by omega] at a1
    have z := Cascade.edit v 4 d
    rw [show (t:Int)-10+↑(4:Nat)=loc t+2 by unfold loc;omega] at z
    have c := ((Select.steps z 1) 4 (by decide)).trans (r d)
    rw [frame,show (t:Int)-10+↑(4:Nat)+↑(1:Nat)=loc t+3 by unfold loc;omega] at c
    exact c
  refine ⟨by rw [put,if_pos rfl],f1,f2,?_,g⟩
  have f3 := g (more e a b)
  have w3 : put (run y 2) (loc t+2) (more e a b)=run y 2 := by
    funext i
    rw [put]
    split
    · subst i;exact f2.symm
    rfl
  rw [w3,←run_add] at f3
  exact f3

theorem ordinary (h : Strip x (↑t-12) 12 (cells a b)) :
    Pop x (loc t) (a || b) (a && b) := by
  have g := pop h (a || b)
  have e : put x (loc t) (a || b)=x := by
    funext i
    rw [put]
    split
    · subst i;exact (lanes h).1.symm
    rfl
  rwa [e,carry] at g

end Rule30.TrackSpool.Quotient.Delay.Compact
