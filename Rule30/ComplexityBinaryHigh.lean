import Rule30.ComplexityBinaryPad

/-!
Most significant bit first. Group four bits for each gate table,
then two bits for the final table of letters. Three more bits choose
a physical command within its octet. Invalid choices are absorbing.
-/
namespace Rule30.Complexity.Packed.Binary
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Op act exec)
open Balanced.Op
open Actions (Cell)
open Positive (Pin Plan load)
open Rotor.Cap (detector)
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200
set_option Elab.async false
variable {α : Type} {b : Bool} {m : Nat}

namespace Top
open High (Machine Output Regular Net)
variable {σ : Type}

def outgoing (g : σ → List σ) : Option σ → List (Option σ)
  | some s => fill 16 (g s)
  | none => List.replicate 16 none

def last (o : Output σ) : Option σ → List Op
  | some s => o s++[idle]
  | none => List.replicate 4 idle

def word (o : Output σ) (gs : Machine σ) := High.produce (last o) (gs.map outgoing)

theorem digit (o : Output σ) (g : σ → List σ) (gs : Machine σ) (s : Option σ) :
    word o (g::gs) s=(outgoing g s).flatMap (word o gs) := rfl

theorem size (o : Output σ) (gs : Machine σ) (h : Regular o gs) (s : Option σ) :
    (word o gs s).length=2^(4*gs.length+2) := by
  induction gs generalizing s with
  | nil =>
    change (last o s).length=4
    cases s with
    | none => rfl
    | some s => rw [last,List.length_append,h.1];rfl
  | cons g gs ih =>
    have r : Regular o gs := ⟨h.1,fun f j=>h.2 f (by simp [j])⟩
    have e : (outgoing g s).length=16 := by
      cases s with
      | none => rfl
      | some i => exact filled _ (by rw [h.2 g (by simp)];decide)
    rw [digit,uniform _ _ _ (ih r),e,List.length_cons,
      show 4*(gs.length+1)+2=4+(4*gs.length+2) by omega,Nat.pow_add 2 4]

theorem idlePath (o : Output σ) (gs : Machine σ) : erase (word o gs none)=[] := by
  induction gs with
  | nil => exact zeros 4
  | cons g gs ih => exact silent 16 (word o gs) ih

theorem preserve (o : Output σ) (gs : Machine σ) (s : σ) :
    erase (word o gs (some s))=erase (High.produce o gs s) := by
  induction gs generalizing s with
  | nil =>
    change erase (o s++[idle])=erase (o s)
    simp [erase]
  | cons g gs ih =>
    exact chunksMap (g s) (High.produce o gs) (word o gs) (idlePath _ _) ih 16

def tape (u : Fin m → Bool) (p : Net m) (j : Fin m) :=
  word (High.out u) (p.map High.step) (some (.inl j))

theorem count (u : Fin m → Bool) (p : Net m) (j : Fin m) :
    (bits (tape u p j)).length=2^(4*p.length+5) := by
  rw [length,tape,size _ _ (High.regular _ _),List.length_map,
    show 4*p.length+5=3+(4*p.length+2) by omega,Nat.pow_add 2 3]

theorem circuit (u : Fin m → Bool) (p : Net m) (j : Fin m) :
    let v := bits (tape u p j)
    (detector.eventually (Rotor.Cap.board v) ↔ High.value u p j=true) ∧
    Rule30.run (raw v) (clock v.length) 0=High.value u p j := by
  have h : Holds (tape u p j) (High.value u p j) :=
    padded (High.correct u p j) (preserve _ _ _)
  dsimp only
  rw [length]
  exact ⟨occurs h,read h⟩

end Top
end Rule30.Complexity.Packed.Binary
