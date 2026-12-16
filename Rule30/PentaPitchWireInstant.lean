import Rule30.PentaPitchWirePair
import Rule30.PentaPitchListenAt
import Rule30.PentaPitchSource

/-! The code itself supplies the needed blank suffix. This yields
one simultaneous two-bit test of the auxiliary arm at site zero. -/
namespace Rule30.Penta.Pitch.Wire.Train.Coil
open Triad (Token)
open Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096

variable {Q : Type} {p : Program Q} {c : Code Q} {d : Token Q}
  {s : Two.Config Q} {w : Supply p c d} {f : Points} {x : Film}

def Space (c : Code Q) := ∀a,c.pos a+5<c.size

theorem alphabetSpace (n : Nat) : Space (alphabet n) := by
  intro a
  have := List.idxOf_lt_length (member a)
  simp only [alphabet]
  omega

theorem blankEnd (l : Space c) (s : Two.Config Q) :
    Safe (Pitch.start c s).length (input c s) := by
  intro j b a
  rw [input]
  have no : ∀ y,(Pitch.start c s)[j]?≠some (some y) := by
    intro y e
    rw [Pitch.start,hit c.bound] at e
    obtain ⟨i,r,rfl⟩ := e
    have u : i<(Triad.beginAt s).length := by
      by_cases z : i<(Triad.beginAt s).length
      · exact z
      rw [List.getElem?_eq_none (by rw [List.length_map];omega)] at r;contradiction
    have g := Nat.mul_le_mul_left c.size u
    rw [Nat.mul_succ] at g
    rw [lengthStart] at a
    have := l y;omega
  cases h : (Pitch.start c s)[j]? with
  | none => rfl
  | some u =>
    cases u with
    | none => rfl
    | some y => exact False.elim (no y h)

theorem tapeLength (l : 10≤c.size) (s : Two.Config Q) : 6≤(Pitch.start c s).length := by
  have z := List.length_pos_iff.mpr (Counter.input_ne s)
  rw [lengthStart,Triad.beginAt,Triad.encoded,List.length_map]
  have e := Nat.mul_le_mul_left c.size (show 1≤(Counter.input s).length from z)
  rw [Nat.mul_one] at e
  omega

def instant (p : Program Q) (c : Code Q) (d : Token Q) (s : Two.Config Q) (x : Film) :=
  alarm (width c.size) (Pitch.start c s).length (input c s) (scanner p c d) x

theorem same (l : Space c) (p : Program Q) (d : Token Q) (s : Two.Config Q) (x : Film) :
    (∃t,instant p c d s x t=true) ↔ ∃t,alarmAt p c d s x t :=
  exact _ _ (widthLarge c) (blankEnd l _)

theorem stamp (l : Space c) (g : Wired p c d s w f)
    (r : 10≤c.size) (e : sampled c f x) (t : Nat) :
    instant p c d s x t=true ↔
      ∃j,t=arrival c j+105*width c.size ∧ Pitch.flag p c d f j=true := by
  rw [instant,time _ _ (widthLarge c) (blankEnd l _)]
  constructor
  · rintro ⟨u,rfl,y⟩
    obtain ⟨j,rfl,z⟩ := (Pitch.stationary g r e u).mp y
    exact ⟨j,rfl,z⟩
  rintro ⟨j,rfl,b⟩
  exact ⟨_,rfl,(Pitch.stationary g r e _).mpr ⟨j,rfl,b⟩⟩

theorem detects (l : Space c) (g : Wired p c d s w f)
    (r : 10≤c.size) (e : sampled c f x) :
    (∃t,instant p c d s x t=true) ↔ ∃j,Pitch.flag p c d f j=true := by
  constructor
  · rintro ⟨t,y⟩
    obtain ⟨j,_,b⟩ := (stamp l g r e t).mp y
    exact ⟨j,b⟩
  rintro ⟨j,y⟩
  exact ⟨_,(stamp l g r e _).mpr ⟨j,rfl,y⟩⟩

end Rule30.Penta.Pitch.Wire.Train.Coil
