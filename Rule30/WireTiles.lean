import Rule30.Wire

/-!
The two constituent words also work in arbitrary order without a
fixed block alignment. Two following tiles always cover a 24-site cone.
-/
namespace Rule30.Wire
open Plan.Planes

def tile (b : Bool) := if b then long else short

private theorem room (a : Bool) : 14 ≤ (tile a).length := by decide +revert

private theorem triple (a b c : Bool) :
    (evolve (tile a ++ (tile b ++ tile c)) 12).take (tile a).length = tile a := by
  decide +revert +kernel

/-- Tile boundaries partition the whole line. -/
structure Tiling (x : Row) where
  value : Int → Bool
  start : Int → Int
  next : ∀ i, start (i+1) = start i + (tile (value i)).length
  cover : ∀ j, ∃ i, start i ≤ j ∧ j < start (i+1)
  cells : ∀ i, slice x (start i) (tile (value i)).length = tile (value i)

theorem Tiling.shift {x : Row} (h : Tiling x) (j : Int) : run x 12 (j+12) = x j := by
  obtain ⟨i, lo, hi⟩ := h.cover j
  rw [h.next] at hi
  let a := tile (h.value i)
  let b := tile (h.value (i+1))
  let c := tile (h.value (i+1+1))
  have three : slice x (h.start i) (a.length+(b.length+c.length)) = a ++ (b ++ c) := by
    unfold a b c
    rw [slice_add, h.cells, ← h.next, slice_add, h.cells, ← h.next, h.cells]
  let n := a.length+b.length+c.length-24
  have hb : 14 ≤ b.length := room _
  have hc : 14 ≤ c.length := room _
  have enough : a.length ≤ n := by
    unfold n
    omega
  have eq : (evolve (a ++ (b ++ c)) 12).take a.length = a := triple _ _ _
  rw [← three, show a.length+(b.length+c.length) = n+2*12 by omega,
      evolve_slice, slice_take _ _ enough] at eq
  have orig : slice x (h.start i) a.length = a := h.cells _
  let k := (j - h.start i).toNat
  have lt : k < a.length := by unfold k a; omega
  have site := point (eq.trans orig.symm) k lt
  rwa [show h.start i + ↑(12:Nat) + k = j+12 by unfold k; omega,
    show h.start i + k = j by unfold k; omega] at site

end Rule30.Wire
