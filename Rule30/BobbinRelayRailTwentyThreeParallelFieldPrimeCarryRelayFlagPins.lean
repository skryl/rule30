import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCarryRelayFlagLead

/-!
Exactly one uncomplemented literal per compact 578-ray card.
The rest of each card is constant, even at the last position before
the active test field.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Pair.Prime.SixPulse.Command.Flag
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Complexity
open Positive (Plan Pin)
open Start (lookup)
open Switch (load_early load_late load_append span_bit)

variable {α : Type}

theorem single (b : Bool) (i : Nat) (l : i<578) :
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
    (r : j<p.length) (l : i<578) :
    Switch.load (cards (bits a p)) s (578*j+i)=
      if i=21 then Positive.load a (lookup p j) else Switch.load (credit false) Switch.zero i := by
  induction p generalizing j with
  | nil => simp at r
  | cons q p ih =>
    rw [bits,List.map_cons,←bits,cards,List.flatMap_cons,←cards,load_append]
    cases j with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,load_early _ _ Switch.zero i (by rw [size];exact l)]
      exact single _ _ l
    | succ j =>
      rw [load_late _ _ _ (by rw [size];omega),size,show 578*(j+1)+i-578=578*j+i by omega]
      exact ih _ (Nat.lt_of_succ_lt_succ r)

theorem card (a : α → Bool) (u : Tally.Program α) (p : Plan α) (s : Tape) (j i : Nat)
    (r : j<p.length) (l : i<578) :
    steps (source a u p s) 2 (Stem.width (magnify u)+(578*j+i))=
      if i=21 then Positive.load a (lookup p j) else Switch.load (credit false) Switch.zero i :=
  (congrFun (lead a u p s) _).trans (read _ _ _ _ _ r l)

theorem constant (b : Bool) : ∃q : Pin α,∀a,b=Positive.load a q := by
  cases b
  · exact ⟨.z,fun _ => rfl⟩
  exact ⟨.o,fun _ => rfl⟩

theorem positive (u : Tally.Program α) (p : Plan α) (i : Nat) (h : i<boundary u p) :
    ∃q : Pin α,∀a s,steps (source a u p s) 2 i=Positive.load a q := by
  by_cases z : i<Stem.width (magnify u)
  · obtain ⟨q,e⟩ := Stem.wire _ _ z
    exact ⟨q,fun a s => e a (tape (cards (bits a p)) s)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt z)
  unfold boundary at h
  rw [show k=578*(k/578)+k%578 by omega]
  by_cases l : k%578=21
  · refine ⟨lookup p (k/578),fun a s => ?_⟩
    rw [card _ _ _ _ _ _ (by omega) (by omega),if_pos l]
  obtain ⟨q,e⟩ : ∃q : Pin α,∀a,Switch.load (credit false) Switch.zero (k%578)=Positive.load a q :=
    constant _
  refine ⟨q,fun a s => ?_⟩
  rw [card _ _ _ _ _ _ (by omega) (by omega),if_neg l,e]

end Field.Pair.Prime.SixPulse.Command.Flag
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
