import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayCascadeSource

/-!
Exactly one uncomplemented literal per compact 232-ray card.
The rest of each card is constant, even at the last position before
the active test field.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Cascade.Head
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

open Rule30.Complexity
open Positive (Plan Pin)
open Start (lookup)
open Switch (load_early load_late load_append span_bit)

variable {α : Type}

theorem single (b : Bool) (i : Nat) (l : i<232) :
    Switch.load (credit b) Switch.zero i=
      if i=21 then b else Switch.load (credit false) Switch.zero i := by
  have c (d : Bool) : credit d=[0]++(Switch.bit (!d)++appendage) := rfl
  have m : span [0]=14 := by rfl
  simp only [c,load_append]
  by_cases e : i<14
  · rw [if_neg (by omega)]
    exact load_early _ _ _ _ (by omega)
  rw [load_late [0] _ i (by omega),load_late [0] _ i (by omega),m]
  by_cases q : i-14<34
  · rw [Switch.single _ _ _ q,Switch.single (!false) (Switch.load appendage Switch.zero) _ q,
        Bool.not_not]
    by_cases h : i=21
    · subst i
      rfl
    rw [if_neg h,if_neg (by omega),if_neg (by omega)]
  rw [if_neg (by omega),load_late (Switch.bit _) _ _ (by rw [span_bit];omega),
    load_late (Switch.bit _) _ _ (by rw [span_bit];omega),span_bit,span_bit]

theorem read (a : α → Bool) (p : Plan α) (s : Tape) (j i : Nat)
    (r : j<p.length) (l : i<232) :
    Switch.load (cards (Flag.bits a p)) s (232*j+i)=
      if i=21 then Positive.load a (lookup p j) else Switch.load (credit false) Switch.zero i := by
  induction p generalizing j with
  | nil => simp at r
  | cons q p ih =>
    rw [Flag.bits,List.map_cons,←Flag.bits,cards,List.flatMap_cons,←cards,load_append]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,load_early _ _ Switch.zero i (by rw [size];exact l)]
      exact single _ _ l
    | succ j =>
      rw [load_late _ _ _ (by rw [size];omega),size,show 232*(j+1)+i-232=232*j+i by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ r)

theorem card (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) (j i : Nat)
    (r : j<p.length) (l : i<232) :
    steps (source a u p s) 2 (Flag.Stem.width u+(232*j+i))=
      if i=21 then Positive.load a (lookup p j) else Switch.load (credit false) Switch.zero i :=
  (congrFun (lead a u p s) _).trans (read _ _ _ _ _ r l)

theorem positive (u : Tally.Program α) (p : Plan α) (i : Nat) (h : i<boundary u p) :
    ∃q : Pin α,∀a s,steps (source a u p s) 2 i=Positive.load a q := by
  by_cases z : i<Flag.Stem.width u
  · obtain ⟨q,e⟩ := Flag.Stem.wire _ _ z
    exact ⟨q,fun a s => e a (tape (cards (Flag.bits a p)) s)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  unfold boundary at h
  rw [show k=232*(k/232)+k%232 by omega]
  by_cases l : k%232=21
  · refine ⟨lookup p (k/232),fun a s => ?_⟩
    rw [card _ _ _ _ _ _ (by omega) (by omega),if_pos l]
  obtain ⟨q,e⟩ : ∃q : Pin α,∀a,Switch.load (credit false) Switch.zero (k%232)=Positive.load a q :=
    Flag.constant _
  refine ⟨q,fun a s => ?_⟩
  rw [card _ _ _ _ _ _ (by omega) (by omega),if_neg l,e]

end Field.Pair.Prime.SixPulse.Command.Cascade.Head
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
