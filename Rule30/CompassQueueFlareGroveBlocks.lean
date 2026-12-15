import Rule30.CompassQueueFlareGrove

/-! The actual individual commands of an active pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
open Pulse (Word)
open CTS (Program Config initial next halted)
open Focus.Path (state plus)

theorem grow (w : Word) :
    Path (home (triple++w)) 3 (side (w++expand)) := by
  constructor
  · simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand]
    <;> rfl
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e; cases e),fun h => (by have a : (0:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (1:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (2:Nat)=5 := congrArg Fin.val h.1;omega)⟩

theorem cross (w : Word) :
    Path (side (triple++w)) 3 (home w) := by
  constructor
  · simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand]
    <;> decide
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with rfl|rfl|rfl
  · exact ⟨(by intro e; cases e),fun h => (by have a : (3:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (4:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : some false=some true := h.2;contradiction)⟩

theorem copyLow (w : Word) :
    Path (home (flag false++w)) 6 (home (w++flag false)) := by
  constructor
  · simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand]
    <;> rfl
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(by intro e; cases e),fun h => (by have a : (0:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (1:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (2:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (3:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (4:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : some false=some true := h.2;contradiction)⟩

theorem copyHigh (w : Word) :
    Path (home (flag true++w)) 6 (home (w++flag true)) := by
  constructor
  · simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand]
    <;> rfl
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(by intro e; cases e),fun h => (by have a : (0:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (1:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (2:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (3:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (4:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : some false=some true := h.2;contradiction)⟩

theorem dropLow (w : Word) :
    Path (side (flag false++w)) 6 (side w) := by
  constructor
  · simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand]
    <;> constructor <;> rfl
  intro i l
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(by intro e; cases e),fun h => (by have a : (3:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : (4:Nat)=5 := congrArg Fin.val h.1;omega)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a : some false=some true := h.2;contradiction)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a := congrArg Fin.val h.1; simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand, target] at a; revert a; decide)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a := congrArg Fin.val h.1; simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand, target] at a; revert a; decide)⟩
  · exact ⟨(by intro e; cases e),fun h => (by have a := congrArg Fin.val h.1; simp [home, side, initial, iterateSource, next, chunk, triple, flag, program, expand, target] at a; revert a; decide)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Grove
