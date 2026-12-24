import Rule30.CouplerStripeRiseScriptPrefix

/-! The finite code is an advanced frame of the one seed.
One bit can cap its future accesses. In the capped case one may
discard every cell farther west before starting. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def load (a : Nat) := frame seed a

def flip (a : Nat) (i : Int) : Row := fun j =>
  if j=i then !load a i else load a j

def trim (a : Nat) (i : Int) : Row := fun j =>
  if j<i then false else flip a i j

variable {a h : Nat} {x : Row} {i u : Int}

theorem loadWide (a : Nat) : Wide (load a) :=
  (wide (shifted Pivot.original a)).mpr (fun _ => ⟨a,fun _ _ => rfl⟩)

theorem cap (d : Hole h i) (f : Diff x (load a) i)
    (l : u<0) (b : ∀j,j<u → x j=false) : Cap x a h i := by
  have y := d.bound
  have g := fixed (shifted Pivot.original a)
  have z : Shared (-14) x seed := fun j e => (f.east j (by omega)).trans (g _ e)
  have w (j : Int) (e : -14≤j) (v : j<0) := (z j e).trans (Depth.origin _ _ v)
  refine ⟨⟨⟨fun j e => z _ (by omega),w _ (by decide) (by decide),
    w _ (by decide) (by decide)⟩,w _ (by decide) (by decide),?_⟩,d,f⟩
  apply Flow.boundedEdge b (n:=(-u).toNat)
  rw [show u+↑(-u).toNat=0 by omega,z _ (by decide)]
  exact (Flow.startEdge true).1

theorem change (a : Nat) (i : Int) : Diff (flip a i) (load a) i := by
  refine ⟨fun j e => by rw [flip,if_neg (by omega)],?_⟩
  simp [flip]

theorem flipped (a : Nat) (d : Hole h i) : Cap (flip a i) a h i := by
  obtain ⟨j,g⟩ := (shifted Pivot.original a).edge
  have y := d.bound
  refine cap d (change ..) (u:=min j i) (by omega) ?_
  intro r v
  rw [flip,if_neg (by omega)]
  exact g.2 r (by omega)

theorem trimmed (a : Nat) (d : Hole h i) : Cap (trim a i) a h i := by
  refine cap d ⟨?_,?_⟩ (u:=i) (by have := d.bound;omega)
    (fun j e => by rw [trim,if_pos e])
  · intro j e
    rw [trim,if_neg (by omega),(change a i).east _ e]
  rw [trim,if_neg (by omega)]
  exact (change a i).bit

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
