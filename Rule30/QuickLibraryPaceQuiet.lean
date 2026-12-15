import Rule30.QuickLibraryPaceCross

/-!
A fixed ten-bit word at sites 0 through 9. It is absent at all
forty-eight spatial offsets in every quiet phase of the finish line,
including offsets that span two tiles.
-/
namespace Rule30.Quick.Seven.Library.Braid.Pace
open Packet Plan.Packed

def marker : Detector where
  start := 0
  pattern := List.ofFn fun i : Fin 10 => pulse.testBit i.val
  nonempty := by intro h;have := congrArg List.length h;rw [List.length_ofFn] at this;contradiction

theorem fires (x : Row) : marker.fires x ↔ Has x 0 10 pulse := by
  simp only [Detector.fires,marker,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
  exact ⟨fun h i hi => (h ⟨i,hi⟩).symm,fun h i => (h _ i.isLt).symm⟩

variable {x : Row} {j : Int} {w z n p : Nat}

theorem no_pulse (h : Has x j w z) (k : Nat) (site : j+↑k=0) (fits : k+10≤w)
    (absent : (z >>> k) % 1024 ≠ pulse) : ¬marker.fires x := by
  intro signal
  have u := (fires x).mp signal
  apply absent
  change (z >>> k) % 2^10=pulse
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i<10
  · rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,h _ (by omega),u i b,
      show j+↑(k+i:Nat)=0+↑i by omega]
    simp [b]
  rw [show pulse=pulse%2^10 by decide]
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  simp [b]

set_option maxHeartbeats 1500000 in
private theorem quiet : ∀ p k : Fin 12, ∀ r : Fin 4,
    let v := Tile.cue.view p.val
    let i := 4*k.val+r.val
    (v >>> i) % 1024 ≠ pulse ∧ (join 1 48 v v >>> i) % 1024 ≠ pulse := by
  decide +kernel

private theorem offsets (p i : Nat) (hi : i<48) :
    let v := Tile.cue.view p
    (v >>> i) % 1024 ≠ pulse ∧ (join 1 48 v v >>> i) % 1024 ≠ pulse := by
  have e := quiet ⟨p%12,by omega⟩ ⟨i/4,by omega⟩ ⟨i%4,by omega⟩
  simp only at e
  rw [show 4*(i/4)+i%4=i by omega,Tile.view_mod _ (q:=p) (by omega)] at e
  exact e

theorem still (h : Bed x j p (track n)) (lo : j-48*↑n≤0) (hi : 10≤j) :
    ¬marker.fires x := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [track_cons] at h
    have head : Has x (j-48) 48 (Tile.cue.view p) := h.head
    have tail : Bed x (j-48) p (track n) := h.tail
    by_cases a : j≤48
    · exact no_pulse head (48-j).toNat (by omega) (by omega) (offsets _ _ (by omega)).1
    by_cases b : 58≤j
    · exact ih tail (by omega) (by omega)
    cases n with
    | zero => omega
    | succ n =>
      rw [track_cons] at tail
      have lower : Has x (j-48-48) 48 (Tile.cue.view p) := tail.head
      have pair := lower.append (m:=48) (b:=Tile.cue.view p)
        (by rw [show j-48-48+↑(48:Nat)=j-48 by omega];exact head)
      exact no_pulse pair (96-j).toNat (by omega) (by omega) (offsets _ _ (by omega)).2

end Rule30.Quick.Seven.Library.Braid.Pace
