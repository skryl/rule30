import Rule30.CompassBellCrestScopeMark

/-!
Four ticks from the standard five-site wave, eight sites suffice
to rule out all initial request words. Every extension of the
incoming five-site mask is allowed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Queue.Flare
open Center.Reverse (word crop short)

private def trace (k : Nat) : Nat :=
  [0x5455545554555455545554555455545554555455545554555455545554555455,
   0xc9c948c9894848c9c9c90848894848c948c948c981480848c9c90848894848c9,
   0x484048002840406040600840284048604840482020400840406008402840486,
   0x4141414044004544414544004401054405400144440144004105440044010544,
   0x141004000404040414100000140404000414000014000404141004001404040].getD k 0

set_option maxHeartbeats 3000000 in
private theorem valid : ∀ j : Fin 4,
    Valid (Queue.Flare.phase j.val) (decide (j.val%2=1)) 8
      (trace j.val) (trace (j.val+1)) := by
  decide +kernel

private theorem lift : ∀ j : Fin 256, (flight 0).testBit (j.val%32)=true →
    (trace 0).testBit j.val=true := by decide +kernel

private theorem left : ∀ j : Fin 256, (trace 4).testBit j.val=true →
    j.val≠124 ∧ ¬(j.val=120 ∨ j.val=122 ∨ j.val=126) := by decide +kernel

variable {x : Row} {a : Int}

private theorem stage (h : Wave x a 0) (t : Nat) (e : t≤4) :
    Band (run x t) (center a t) (Queue.Flare.phase t) 8 (trace t) := by
  induction t with
  | zero =>
    refine ⟨h.1,lift ⟨_,short _ _ 8⟩ ?_⟩
    have g : word x (center a 0) 8%32=word x (center a 0) 5 := by
      have r (n : Nat) := crop x (center a 0) n
      have r1 := r 7
      have r2 := r 6
      have r3 := r 5
      simp only [Nat.reduceAdd] at r1 r2 r3
      omega
    dsimp only
    rw [run,g];exact h.2
  | succ t ih =>
    have v := (ih (by omega)).next (valid ⟨t,by omega⟩)
    have b : center a t-back (decide (t%2=1))=center a (t+1) := by
      unfold center back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    have c : Queue.Flare.phase t+39-back (decide (t%2=1))=Queue.Flare.phase (t+1) := by
      unfold Queue.Flare.phase back
      split <;> rename_i g <;> simp only [decide_eq_true_eq] at g <;> omega
    rw [run,←b,←c]
    exact v

theorem propagated (h : Wave x a 0) {j : Int} (p : 0≤j) (g : j%143=20) (r : a-2=j)
    {k : Nat} (l : 0<k) : Signature (run x 4) j (k=0) := by
  have z := stage h 4 (by decide)
  rw [show center a 4=j by unfold center;omega] at z
  have d := left ⟨_,short _ _ 8⟩ z.2
  apply signature p (.inl g) (z.1.phase (by unfold Queue.Flare.phase;omega))
  · rw [if_neg (by omega)];exact d.1
  rw [fresh,if_neg (by omega)]
  exact iff_of_false d.2 (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
