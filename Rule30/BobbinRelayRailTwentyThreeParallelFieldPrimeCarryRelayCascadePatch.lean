import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeProgram
import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayMotionPins

/-!
On the actual initial row each field is fixed or carries a
single unchanged input. A complete field passes the two-tick shift
on to the next, even across an active test.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)
open Trio.Logic (Prefix)

variable {x y s : Tape} {n i j k m l t : Nat} {a : Fin 5} {b d : Bool}

open Trio.Logic.Store
open Rule30.Complexity
open Positive (Pin)

variable {α : Type}

abbrev Piece (α : Type) := (α → Bool) → Tape → Tape

structure Patch (f : Piece α) (m : Nat) : Prop where
  wire : ∀i<m,∃p : Pin α,∀r s,fillTrace Switch.two (f r s) i=Positive.load r p
  past : ∀r s,drop (fillTrace Switch.two (f r s)) m=fillTrace Switch.two s

variable {f g : Piece α}

theorem Patch.link (p : Patch f m) (q : Patch g n) :
    Patch (fun r s => f r (g r s)) (m+n) := by
  constructor
  · intro i e
    by_cases h : i<m
    · obtain ⟨a,v⟩ := p.wire i h
      exact ⟨a,fun r s => v r (g r s)⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    obtain ⟨a,v⟩ := q.wire k (by omega)
    exact ⟨a,fun r s => (congrFun (p.past r (g r s)) k).trans (v r s)⟩
  intro r s
  rw [Rec.split,p.past,q.past]

theorem Patch.empty : Patch (α:=α) (fun _ => id) 0 :=
  ⟨fun i e => False.elim (by omega),fun _ _ => by funext i;simp [drop]⟩

theorem Patch.plate (v : List Tile) : Patch (α:=α) (fun _ => tape v) (span v) := by
  constructor
  · intro i h
    obtain ⟨a,e⟩ := Flag.constant (α:=α) (Switch.load v Switch.zero i)
    refine ⟨a,fun r s => ?_⟩
    rw [Switch.shifted,Switch.load_early _ _ Switch.zero i h,e]
  intro r s
  rw [Switch.shifted,Switch.load_tail]

theorem Patch.check (j : Nat) : Patch (α:=α) (fun _ => stock j) (width j) := by
  constructor
  · intro i h
    obtain ⟨a,e⟩ := Flag.constant (α:=α) (fillTrace Switch.two (stock j Switch.zero) i)
    exact ⟨a,fun r s => (fillLocalMany ((size j).same s Switch.zero) Switch.two i h).trans (e r)⟩
  intro r s
  have d : drop (stock j s) (cover j)=tape Flag.adapter s := (shield j).endAt _
  funext k
  rw [drop,width,Nat.add_assoc,Motion.far _ _ _ (by omega),d,Switch.shifted]
  exact congrFun (Switch.load_tail Flag.adapter (fillTrace Switch.two s)) k

theorem Patch.instruction (h : Item α) :
    Patch (fun r => Motion.record h.1 (bit r h)) 5850 := by
  constructor
  · intro i l
    by_cases e : i=1323
    · refine ⟨h.2,fun r s => ?_⟩
      rw [Motion.single _ _ _ _ l,if_pos e]
      rfl
    obtain ⟨a,v⟩ := Flag.constant (α:=α) (Motion.fixed h.1 i)
    refine ⟨a,fun r s => ?_⟩
    rw [Motion.single _ _ _ _ l,if_neg e,v]
  exact fun _ _ => Motion.after _ _ _

end Field.Pair.Prime.SixPulse.Command.Cascade
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
