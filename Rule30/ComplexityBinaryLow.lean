import Rule30.ComplexityBinaryPad

/-!
Least significant bit first. Remember an octet index and a
single low table state, with a distinguished invalid address.
All invalid choices ultimately emit the identity octet.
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

namespace Bottom
open Low (Layer)
open Symbolic (Move play)
open Pulse.Five (Formula)
variable {σ : Type} {k : Nat}

def step : Option (σ → σ) → Option σ → Option σ
  | none,_ => none
  | some f,x => x.map f

def digits (s : List σ) (k : Nat) : List (Layer σ) → List (Option σ)
  | [] => fill (2^k) s
  | g::gs => (fill 16 g).flatMap (fun v=>(digits s k gs).map (step v))

theorem size (s : List σ) (l : s.length≤2^k) (gs : List (Layer σ)) (h : ∀g∈gs,g.length=13) :
    (digits s k gs).length=2^(4*gs.length+k) := by
  induction gs with
  | nil => simpa using filled s l
  | cons g gs ih =>
    rw [digits,uniform _ _ (2^(4*gs.length+k)) (by
        intro v;rw [List.length_map,ih (by intro f j;exact h f (by simp [j]))]),
      filled _ (by rw [h g (by simp)];decide),List.length_cons,
      show 4*(gs.length+1)+k=4+(4*gs.length+k) by omega,Nat.pow_add 2 4]

theorem preserve (s : List σ) (k : Nat) (gs : List (Layer σ)) (f : σ → Op) :
    erase ((digits s k gs).map (output f))=erase ((Low.generate s gs).map f) := by
  induction gs generalizing f with
  | nil => exact keep f _ _
  | cons g gs ih =>
    rw [digits,Low.generate,List.map_flatMap,List.map_flatMap]
    refine chunksMap g (fun t=>(List.map t (Low.generate s gs)).map f)
      (fun t=>((digits s k gs).map (step t)).map (output f)) ?_ ?_ 16
    · dsimp only
      rw [List.map_map,List.map_eq_replicate_iff.mpr
        (show ∀a∈digits s k gs,(output f ∘ step none) a=idle from fun _ _=>rfl)]
      exact zeros _
    intro u
    dsimp only
    rw [List.map_map,List.map_map,←ih (f ∘ u)]
    have w : output f ∘ step (some u)=output (f ∘ u) := by
      funext x
      cases x <;> rfl
    rw [w]

variable [DecidableEq α]
def tape (f : Formula α) (k : Nat) (qs : List (Move α)) :=
  (digits (Low.sheet f) k (qs.map Low.stage)).map (output (Balanced.select (fun _=>false)))

theorem count (f : Formula α) (qs : List (Move α)) (l : (Low.sheet f).length≤2^k) :
    (bits (tape f k qs)).length=2^(3+(4*qs.length+k)) := by
  rw [length,tape,List.length_map,size _ l _ (by
    intro g e
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp e
    exact Low.arity q),List.length_map,Nat.pow_add 2 3]

theorem quantified (f : Formula α) (qs : List (Move α)) (k : Nat)
    (_l : (Low.sheet f).length≤2^k) :
    let v := bits (tape f k qs)
    let ans := play f.eval qs (fun _=>false)
    (detector.eventually (Rotor.Cap.board v) ↔ ans=true) ∧
    Rule30.run (raw v) (clock v.length) 0=ans := by
  have g : Holds (Low.strip f qs) (play f.eval qs (fun _=>false)) :=
    (Low.sheetGood f).full qs ⟨_,Low.sheetSize f⟩ (fun _=>false)
  have h : Holds (tape f k qs) (play f.eval qs (fun _=>false)) :=
    padded g (preserve _ _ _ _)
  dsimp only
  rw [length]
  exact ⟨occurs h,read h⟩

end Bottom
end Rule30.Complexity.Packed.Binary
