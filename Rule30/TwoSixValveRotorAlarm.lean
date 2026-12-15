import Rule30.TwoSixValveRotor

/-!
Eight cells suffice for a single event every 64 ticks on one
input, with no false positives on any other input or phase.
The detector moves with the right edge.
-/
namespace Rule30.Two.Six.Valve.Rotor
open Ruler (frame)
open Packet (evolve)

def detector : Detector := ⟨0,List.ofFn (fun j : Fin 8 => (193:Nat).testBit j.val),
  by intro h;have := congrArg List.length h;simp at this⟩

theorem read {u : Row} {v : Nat} (h : ∀ i : Nat, u i=v.testBit i) :
    detector.fires u ↔ v%2^8=193 := by
  have e : detector.fires u ↔ ∀ i : Nat, i<8 → v.testBit i=(193:Nat).testBit i := by
    simp only [Detector.fires,detector,List.length_ofFn,Int.zero_add,List.get_eq_getElem,
      List.getElem_ofFn,h]
    exact ⟨fun g i l => g ⟨i,l⟩,fun g i => g i.val i.isLt⟩
  rw [e]
  constructor
  · intro f
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases l : i<8
    · simp [l,f i l]
    have g := Nat.testBit_lt_two_pow (show 193<2^i from
      Nat.lt_of_lt_of_le (show 193<2^8 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [l,g]
  intro f i l
  have q := congrArg (fun w : Nat => w.testBit i) f
  change (v%2^8).testBit i=(193:Nat).testBit i at q
  rw [Nat.testBit_mod_two_pow] at q
  simpa [l] using q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem pulse (x y : Bool) (t : Fin 64) :
    (evolve (code x y) t.val)%2^8=193 ↔ x=true ∧ y=false ∧ t.val=7 := by
  decide +revert +kernel

variable {u : Row} {x y : Bool}

theorem Held.alarm (h : Held u x y) (t : Nat) :
    detector.fires (frame u t) ↔ x=true ∧ y=false ∧ t%64=7 :=
  (read (h.phase t)).trans (pulse x y ⟨_,Nat.mod_lt _ (by decide)⟩)

theorem Held.awake (h : Held u x y) :
    (∃ t, detector.fires (frame u t)) ↔ x=true ∧ y=false := by
  constructor
  · rintro ⟨t,q⟩
    obtain ⟨a,b,_⟩ := (h.alarm t).mp q
    exact ⟨a,b⟩
  exact fun g => ⟨7,(h.alarm 7).mpr ⟨g.1,g.2,rfl⟩⟩

end Rule30.Two.Six.Valve.Rotor
