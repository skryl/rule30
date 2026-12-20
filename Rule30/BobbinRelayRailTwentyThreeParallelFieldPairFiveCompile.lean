import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairFiveTransposition

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Construct every map by assigning its five outputs in order. Until a label is assigned, its image stays distinct from every other image. A repeated requested output uses one directed merge. A new output only needs a transposition.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Five
open Link

variable {x s : Tape} {n : Nat} {j : Fin 5}

def earlier (f : Map) (i : Digit) :=
  (List.finRange 5).any (fun j => decide (j.val<i.val ∧ f j=f i))

theorem found (f : Map) (i : Digit) :
    earlier f i=true ↔ ∃j,j.val<i.val ∧ f j=f i := by
  have g : ∀j : Fin 5, j ∈ List.finRange 5 := by decide +kernel
  simp [earlier,g]

def extend (f : Map) (i : Digit) (w : List Op) :=
  w++if earlier f i then redirect (apply w i) (f i) else word (apply w i) (f i)

def build (f : Map) : Nat → List Op
  | 0 => []
  | k+1 => extend f ⟨k%5,Nat.mod_lt _ (by decide)⟩ (build f k)

def complete (f : Map) := build f 5
def OneToOne (f : Map) := ∀i j,f i=f j → i=j

structure Built (f : Map) (k : Nat) (w : List Op) : Prop where
  early : ∀i : Digit,i.val<k → apply w i=f i
  late : ∀i j : Digit,k≤i.val → apply w i=apply w j → i=j
  pure : OneToOne f → Op.m ∉ w

theorem Built.advance {f : Map} {i : Digit} {w : List Op} (h : Built f i.val w) :
    Built f (i.val+1) (extend f i w) := by
  rw [extend]
  by_cases q : earlier f i=true
  · rw [if_pos q]
    obtain ⟨v,l,m⟩ := (found f i).mp q
    constructor
    · intro r g
      rw [append,overwrite]
      by_cases e : r=i
      · subst r;rw [if_pos rfl]
      rw [if_neg (fun d => e (h.late i r (by omega) d.symm).symm)]
      exact h.early r (by have ne : r.val≠i.val := fun k => e (Fin.ext k);omega)
    · intro r s g d
      have u : apply w r≠apply w i := fun e => by have := congrArg Fin.val (h.late r i (by omega) e);omega
      have a : apply w r≠f i := fun e => by
        have := congrArg Fin.val (h.late r v (by omega) (e.trans (m.symm.trans (h.early v l).symm)))
        omega
      rw [append,append,overwrite,overwrite,if_neg u] at d
      split at d
      · exact False.elim (a d)
      exact h.late r s (by omega) d
    · intro e
      have := congrArg Fin.val (e v i m)
      omega
  rw [if_neg q]
  constructor
  · intro r g
    rw [append,(transposition _ _).2,exchange]
    by_cases e : r=i
    · subst r;rw [if_pos rfl]
    have a : r.val<i.val := by have ne : r.val≠i.val := fun k => e (Fin.ext k);omega
    have u : f r≠f i := fun d => q ((found f i).mpr ⟨r,a,d⟩)
    rw [if_neg (fun d => e (h.late i r (by omega) d.symm).symm),h.early r a,if_neg u]
  · intro r s g d
    rw [append,append,(transposition _ _).2,(transposition _ _).2] at d
    apply h.late r s (by omega)
    have v := congrArg (exchange (apply w i) (f i)) d
    rwa [involution,involution] at v
  · intro e d
    rcases List.mem_append.mp d with d|d
    · exact h.pure e d
    exact (transposition _ _).1 d

theorem built (f : Map) (k : Nat) (l : k≤5) : Built f k (build f k) := by
  induction k with
  | zero =>
    exact ⟨fun _ h => by omega,fun _ _ _ e => e,fun _ => by simp [build]⟩
  | succ k ih =>
    have r : k<5 := by omega
    rw [build]
    have g := (ih (by omega)).advance (i:=⟨k,r⟩)
    simpa only [Nat.mod_eq_of_lt r] using g

theorem correct (f : Map) : apply (complete f)=f := by
  funext i
  exact (built f 5 (by decide)).early i i.isLt

theorem permutation {f : Map} (h : OneToOne f) : Op.m ∉ complete f :=
  (built f 5 (by decide)).pure h

end Five

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
