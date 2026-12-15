import Rule30.ForwardLoomBendIntake
import Rule30.ForwardLoomBendQuiet

/-! Load the receiver at the western writer of the second bend.
The western preparation works for every incoming bit and for
independent rereads in each of the two rounds. -/
namespace Rule30.ForwardLoom.Bend.Intake
open HiddenTile Ruler
open HiddenTile.Relay (play)
open HiddenTile.Cascade (set change)

def secondBars (t : Nat) := (play (frame2 false) t)%4
def firstBars (t : Nat) := (play (payload false) t)%4
def second (q : Bool) (y : Row) := Restart.under secondBars (-8) 6 (stage q y)
def first (q : Bool) (y : Row) := Restart.under firstBars (-14) 10 (second q y)

def Turn (x : Row) (a q : Bool) (y : Row) : Prop :=
  Next x a ∧ ∀ i, i< -14 → x i=second q y i
def Contact (x : Row) (a q : Bool) (y : Row) : Prop :=
  Port x a ∧ ∀ i, i< -24 → x i=first q y i

variable {x y : Row} {q a : Bool}

theorem Turn.program (g : Turn x a q y) (v : Bool) :
    let z := set x (-4) v
    Round z (-4) v ∧ Armed (run z 6) q y := by
  refine ⟨g.1.returning _,?_⟩
  have e := Cascade.edit g.1 10 v
  rw [show (-14:Int)+↑(10:Nat)= -4 by decide] at e
  have h : ∀ b c,∀ i : Fin 6,(play (change (frame2 b) 10 c) i.val)%2^2=secondBars i.val :=
    by decide +kernel
  apply Restart.realized (x:=set x (-4) v) (t:=0) (d:=6) (c:=secondBars)
  · intro i l
    rw [run,Cascade.set,if_neg (by omega),g.2 _ (by omega)]
    rfl
  intro r l
  rw [Nat.zero_add]
  exact (Relay.evolve e r).trim (by omega) (h a v ⟨r,l⟩)

theorem Turn.natural (g : Turn x a q y) : Round x (-4) (!a) ∧ Armed (run x 6) q y := by
  have e := g.program (x (-4))
  dsimp only at e
  rwa [unchanged,g.1.bits.2] at e

theorem Contact.program (g : Contact x a q y) (u : Bool) :
    let z := set x 0 u
    Round z 0 u ∧ Turn (run z 10) u q y := by
  obtain ⟨f,k,_⟩ := g.1.program u
  refine ⟨f,k,?_⟩
  have e := Cascade.edit g.1.1 24 u
  rw [show (-24:Int)+↑(24:Nat)=0 by decide] at e
  have h : ∀ b c,∀ i : Fin 10,(play (change (payload b) 24 c) i.val)%2^2=firstBars i.val :=
    by decide +kernel
  apply Restart.realized (x:=set x 0 u) (t:=0) (d:=10) (c:=firstBars)
  · intro i l
    rw [run,Cascade.set,if_neg (by omega),g.2 _ (by omega)]
    rfl
  intro r l
  rw [Nat.zero_add]
  exact (Relay.evolve e r).trim (by omega) (h a u ⟨r,l⟩)

theorem Contact.natural (g : Contact x a q y) : Round x 0 a ∧ Turn (run x 10) a q y := by
  have e := g.program (x 0)
  dsimp only at e
  rwa [unchanged,g.1.bit] at e

theorem Contact.writer (g : Contact x a q y) :
    Armed (run x 16) q y ∧ run x 16 (-8)=(!a) ∧ run x 20 (-4)=(!a) := by
  obtain ⟨r,h⟩ := g.natural.2.natural
  rw [show 16=10+6 by decide,show 20=10+10 by decide,run_add,run_add]
  exact ⟨h,r.2.1,r.2.2.1⟩

end Rule30.ForwardLoom.Bend.Intake
