import Rule30.DoubleTapePentRadixPairRun

/-! Independent changes of both generated digits. Each of the four
single-cell edits also has a certificate with no further edits.
Arbitrary replacements at the input side generate all four stored pairs. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first second third replace)

def dataA (x : Row) (b : Bool) := replace (run x 64493) 2323 b
def dataB (x : Row) (b : Bool) := replace (run x 67145) 1099 b
def writeA (x : Row) (a : Bool) := replace (run x 65778) 1742 a
def writeB (x : Row) (b : Bool) := replace (run x 68430) 518 b
def both (x : Row) (a b : Bool) := run (replace (run (writeA x a) 2652) 518 b) 1107
def alter (x : Row) (u v : Bool) := run (replace (run (dataA x u) 2652) 1099 v) 2392

variable {x : Row} {p : Stream} {n : Nat} {i : Value}

theorem stored {j : Value} {a b : Bool} (g : Ready x p n (store j a b)) :
    InputScan x p n (third j) a b := by
  have h := g.scan
  rwa [store,(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2] at h

theorem Ready.writeA (g : Ready x p n i) (a : Bool) :
    let z := Pair.writeA x a
    run z 1367 1099=(p n).2 ∧ run z 2652 518=right i (p n).2 ∧
      Ready (run z 3759) p (n+1) (store i a (right i (p n).2)) := by
  have h := g.round.outA.send a
  have k := h.emit
  rw [←run_add] at k
  have q := k.finish
  rw [←run_add] at q
  exact ⟨h.bit,k.bit,q⟩

theorem Ready.writeB (g : Ready x p n i) (b : Bool) :
    Ready (run (Pair.writeB x b) 1107) p (n+1) (store i (left i (p n).1) b) :=
  g.round.outB.send b

theorem Ready.both (g : Ready x p n i) (a b : Bool) :
    Ready (Pair.both x a b) p (n+1) (store i a b) ∧
      InputScan (Pair.both x a b) p (n+1) (run x 63141 2951) a b := by
  have h := (g.round.outA.send a).emit
  rw [←run_add] at h
  have q : Ready (Pair.both x a b) p (n+1) (store i a b) := h.send b
  rw [g.round.scan.three.bit]
  exact ⟨q,Pair.stored q⟩

theorem Ready.dataA (g : Ready x p n i) (u : Bool) :
    let z := Pair.dataA x u
    run z 1285 1742=left i u ∧ run z 2652 1099=(p n).2 ∧
      run z 3937 518=right i (p n).2 ∧
      Ready (run z 5044) p (n+1) (store i (left i u) (right i (p n).2)) := by
  have h := (g.round.inA.set u).emit
  have a := h.next
  rw [←run_add] at a
  have b := a.emit
  rw [←run_add] at b
  have q := b.finish
  rw [←run_add] at q
  exact ⟨h.bit,a.bit,b.bit,q⟩

theorem Ready.dataB (g : Ready x p n i) (v : Bool) :
    let z := Pair.dataB x v
    run z 1285 518=right i v ∧
      Ready (run z 2392) p (n+1) (store i (left i (p n).1) (right i v)) := by
  have h := (g.round.inB.set v).emit
  have q := h.finish
  rw [←run_add] at q
  exact ⟨h.bit,q⟩

theorem Ready.alter (g : Ready x p n i) (u v : Bool) :
    Ready (Pair.alter x u v) p (n+1) (advance (u,v) i) := by
  have h := (g.round.inA.set u).emit.next
  rw [←run_add] at h
  have q := (h.set v).emit.finish
  rwa [←run_add] at q

theorem Ready.independent (g : Ready x p n i) (a b : Bool) :
    let z := Pair.alter x (parity i ^^ a) (third i ^^ b)
    Ready z p (n+1) (store i a b) ∧ InputScan z p (n+1) (third i) a b := by
  have h := g.alter (parity i ^^ a) (third i ^^ b)
  have same : advance (parity i ^^ a, third i ^^ b) i=store i a b := by
    unfold advance left right
    simp
  rw [same] at h
  exact ⟨h,Pair.stored h⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair
