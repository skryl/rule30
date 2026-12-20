import Rule30.BobbinLogicReturnCallsAgesSeedMiddle

/-! For a cyclic tag program with a nonempty appendant, searching the
framed two-stack controller table is exactly equivalent to searching
a single finite word. Every accepted seed gives exhaustion equivalence.
This does not assert the existence of an accepted seed. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
open HiddenTile.Ivy.Fifo (Word line)
open Tail
open Action (below)
set_option Elab.async false
set_option maxRecDepth 12000

def block (t : Program) : Block :=
  ⟨t,⟨bodyMiddle t.middle,below t.last (idle 81)⟩⟩

theorem block_eq {w : Bool → Word} {f : Bool → Program} {c : Block} {u : Program}
    {e : Bool} (g : Valid e w c f u) : block c.test=c := by
  have a : bodyMiddle c.test.middle=c.data.middle := (g.1 true).1.2
  have b : below c.test.last (idle 81)=c.data.last := (g.1 true).2.2
  rw [block,a,b]

def rebuild (p : CTS.Program) (j : Fin p.size) (w : Tape) : Tail.Plan p where
  active i e := block ⟨middleAt (p:=p) j w i e,lastAt (p:=p) j w i e⟩
  moving i := block (echoAt (p:=p) j w i)

def check (p : CTS.Program) (j : Fin p.size) (w : Tape) :=
  Tail.check (rebuild p j w)

variable {p : CTS.Program} {d f : Tail.Plan p} {j : Fin p.size}

theorem rebuilt (h : Closed d) (ne : p.rules j≠[]) : rebuild p j (seed d j)=d := by
  have a : (rebuild p j (seed d j)).active=d.active := by
    funext i e
    simp only [rebuild,middle_eq h ne,last_eq h ne,activeLast]
    exact block_eq ((h i).2 e)
  have b : (rebuild p j (seed d j)).moving=d.moving := by
    funext i
    simp only [rebuild,echo_eq h ne]
    exact block_eq (h i).1
  change Tail.Plan.mk (rebuild p j (seed d j)).active (rebuild p j (seed d j)).moving=d
  rw [a,b]

theorem injective (h : Closed d) (g : Closed f) (ne : p.rules j≠[])
    (a : seed d j=seed f j) : d=f := by
  have b := rebuilt h ne
  rw [a,rebuilt g ne] at b
  exact b.symm

theorem complete (h : Closed d) (ne : p.rules j≠[]) : check p j (seed d j)=true := by
  rw [check,rebuilt h ne]
  exact decide_eq_true h

theorem search (ne : p.rules j≠[]) :
    (∃d : Tail.Plan p,Closed d) ↔ ∃w,check p j w=true := by
  constructor
  · rintro ⟨d,h⟩
    exact ⟨_,complete h ne⟩
  rintro ⟨w,a⟩
  exact ⟨rebuild p j w,of_decide_eq_true a⟩

theorem verified {w : Tape} (ok : check p j w=true) (xs : Word) :
    (∃t,line source (Tail.tape (rebuild p j w) xs) t=[]) ↔ ∃t,line p xs t=[] :=
  Tail.verified _ ok xs

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages.Seed
