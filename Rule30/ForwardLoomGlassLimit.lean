import Rule30.ForwardLoomGlassDeck

/-! A pointwise construction for all commands at once. The resulting
row is computable at each cell. No periodicity is claimed at the
western end of this infinite stack. -/
namespace Rule30.ForwardLoom.Glass.Deck
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ruler (frame)
variable {r : Nat} (q : Deck r) (f : Rule)

def line : Row := fun z => (q.stack f (q.c.d-z).toNat).c.x z

theorem eventual (z : Int) (n : Nat) (l : q.c.d-↑n≤z) :
    q.line f z=(q.stack f n).c.x z :=
  (q.stable f _ _ z (by omega) (by omega)).symm

theorem top (z : Int) (l : q.c.d≤z) : q.line f z=q.c.x z :=
  q.eventual f z 0 (by omega)

theorem retain (i : Nat) (z : Int) (l : slot (q.stack f (i+1)).c i-2≤z) :
    q.line f z=(q.stack f (i+1)).c.x z := by
  let m := i+1+(q.c.d-z).toNat
  rw [q.eventual f z m (by unfold m;omega)]
  exact (q.anchored f i m (by unfold m;omega)).x _ l

private theorem frontier (i : Nat) :
    let c := (q.stack f (i+1)).c
    slot c i-2≤c.tap i := by
  let c := (q.stack f (i+1)).c
  have g : slot c i<c.tap i := c.decreasing (by omega)
  change slot c i-2≤c.tap i
  omega

def full : Deck r where
  c := {
    x := q.line f
    d := q.c.d
    P := q.c.P
    E := q.c.E
    H := by
      intro j l
      rw [Ruler.same (q.top f) _ _ l,q.top f _ l,q.c.H _ l]
    B := fun i => (q.stack f (i+1)).c.distance i
    L := by
      intro i
      have h := q.header f (i+1)
      rw [←h.d,←h.P,←Clock.tap,Ruler.same (q.retain f i) _ _ (q.frontier f i),
        q.retain f i _ (q.frontier f i)]
      exact ((q.stack f (i+1)).c.change i).1
  }
  power := q.power

theorem same : Covers (q.full f).c q.c q.c.d :=
  ⟨rfl,rfl,rfl,q.top f⟩

theorem frozen (i : Nat) :
    Covers (q.full f).c (q.stack f (i+1)).c (slot (q.stack f (i+1)).c i-2) :=
  let h := q.header f (i+1)
  ⟨h.d.symm,h.P.symm,h.E.symm,q.retain f i⟩

theorem every (i : Nat) : Ready f (q.full f).c i :=
  (q.frozen f i).ready (Int.le_refl _) (q.all f (i+1) i (by omega))

end Rule30.ForwardLoom.Glass.Deck
