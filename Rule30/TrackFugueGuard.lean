import Rule30.TrackFugueRails

/-! A 30-cell stationary subpattern of the detector. No pair of
letter blocks produces it at any position, on any of twelve phases. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet
open Plan.Packed (ones)
set_option Elab.async false
set_option maxRecDepth 3500
set_option maxHeartbeats 5000000

def mark : Nat := 596119073
def stamped (n : Nat) (a : Nat) (z : Int) (p : 0<n) : Detector where
  start := z
  pattern := List.ofFn fun i : Fin n => a.testBit i.val
  nonempty := by intro e;have h := congrArg List.length e;simp only [List.length_ofFn,List.length_nil] at h;omega
def flag := stamped 30 mark 1302 (by decide)

theorem stamped_iff {n : Nat} {a : Nat} {z : Int} {p : 0<n} {x : Row} :
    (stamped n a z p).fires x ↔ Has x z n a := by
  simp only [Detector.fires,stamped,List.get_eq_getElem,List.getElem_ofFn]
  constructor
  · intro h i l;exact (h ⟨i,by simpa using l⟩).symm
  intro h i;exact (h i.val (by simpa using i.isLt)).symm

theorem compare {x : Row} {z : Int} {w a b n i : Nat} (f : Has x z w a) (l : i+n≤w) :
    Has x (z+i) n b ↔ agree n (a >>> i) b=true := by
  have d : Has x (z+i) n (a >>> i) := by
    intro j g;rw [Nat.testBit_shiftRight,f _ (by omega),Int.natCast_add,Int.add_assoc]
  constructor
  · intro h
    rw [agree,beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases e : k<n
    · simp [Nat.testBit_and,e,d k e,h k e]
    simp [Nat.testBit_and,e]
  exact d.replace (Nat.le_refl _)

private theorem avoid (a b : Bool) :
    ∀ t : Fin 12, ∀ j : Fin 230,
    agree 30 (both (some a) (some b) t.val >>> j.val) mark=false := by
  cases a <;> cases b <;> decide +kernel

theorem missing (a b : Bool) (t j : Nat) (l : j<230) :
    agree 30 (both (some a) (some b) t >>> j) mark=false := by
  have h := avoid a b ⟨t%12,by omega⟩ ⟨j,l⟩
  simpa only [both,wrapped] using h

end Rule30.TrackFugue
