import Rule30.QuickLibraryLookupCell

/-!
A waiting table cannot imitate a pulse at any spatial offset.
This includes observations spanning two arbitrary cells.
-/
namespace Rule30.Quick.Seven.Library.Braid.Lookup
open Packet Plan.Packed Pace

variable {x : Row} {j : Int} {p : Table} {n t : Nat}

set_option maxHeartbeats 3000000 in
private theorem quiet (b c : Bool) : ∀ t k : Fin 12, ∀ r : Fin 8,
    let v := (Tile.cell b).view t.val
    let w := (Tile.cell c).view t.val
    let i := 8*k.val+r.val
    (v >>> i) % 1024 ≠ Pace.pulse ∧ (join 1 96 v w >>> i) % 1024 ≠ Pace.pulse := by
  cases b <;> cases c <;> decide +kernel

private theorem offsets (b c : Bool) (t i : Nat) (hi : i<96) :
    let v := (Tile.cell b).view t
    let w := (Tile.cell c).view t
    (v >>> i) % 1024 ≠ Pace.pulse ∧ (join 1 96 v w >>> i) % 1024 ≠ Pace.pulse := by
  have e := quiet b c ⟨t%12,by omega⟩ ⟨i/8,by omega⟩ ⟨i%8,by omega⟩
  simp only at e
  rw [show 8*(i/8)+i%8=i by omega,Tile.view_mod (.cell b) (q:=t) (by omega),
    Tile.view_mod (.cell c) (q:=t) (by omega)] at e
  exact e

theorem still (h : Bed x j t (cells p n)) (lo : j-96*↑n≤0) (hi : 10≤j) :
    ¬Pace.marker.fires x := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [cells] at h
    have head : Has x (j-96) 96 ((Tile.cell (p n)).view t) := h.head
    have tail : Bed x (j-96) t (cells p n) := h.tail
    by_cases a : j≤96
    · exact no_pulse head (96-j).toNat (by omega) (by omega)
        (offsets _ false _ _ (by omega)).1
    by_cases b : 106≤j
    · exact ih tail (by omega) (by omega)
    cases n with
    | zero => omega
    | succ n =>
      rw [cells] at tail
      have lower : Has x (j-96-96) 96 ((Tile.cell (p n)).view t) := tail.head
      have pair := lower.append (m:=96) (b:=(Tile.cell (p (n+1))).view t)
        (by rw [show j-96-96+↑(96:Nat)=j-96 by omega];exact head)
      exact no_pulse pair (192-j).toNat (by omega) (by omega)
        (offsets _ _ _ _ (by omega)).2

end Rule30.Quick.Seven.Library.Braid.Lookup
