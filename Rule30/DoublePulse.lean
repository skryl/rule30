import Rule30.DoublePulseClear
import Rule30.DoublePulseSteer

/-!
The pulse compiler supplies both the one-site time code and the
stationary eleven-site display, on the same orbit. Nonzero tags are
the only places at which the low nine sites can match the marker.
-/
namespace Rule30.Double.Pulse
open Guard (Match miss)

private theorem at_slot (x n : Nat) (tag : Nat → Fin 4) {i j : Nat}
    (le : j≤n) (lt : i<64) :
    Match (rayWord x n tag (64*j+i)) (if i=0 then (tag j).val else 0) := by
  have l : 64*j+i<80+64*n := by omega
  by_cases dark : slot (tag j) i=false
  · have b : (rayWord x n tag (64*j+i)).testBit 0=false := by
      rw [rayWord,path_bit l,sample_at tag le lt,dark]
    rw [Nat.testBit_zero,decide_eq_false_iff_not] at b
    have a : (if i=0 then (tag j).val else 0)=0 := by
      split
      · rename_i e
        subst i
        exact (show ∀ t : Fin 4, slot t 0=false → t.val=0 by decide) _ dark
      rfl
    rw [a]
    exact miss (by omega)
  have nz : (tag j).val≠0 := fun e => dark (slot_empty e i)
  by_cases z : i=0
  · subst i
    rw [Nat.add_zero,if_pos rfl]
    have e := final_word x n tag le nz
    have a : rayWord x n tag (64*j)%512=167 := by omega
    rw [Match,observe,if_pos a,a,Nat.shiftRight_eq_div_pow]
    omega
  rw [if_neg z]
  apply miss
  by_cases early : i≤10
  · exact no_early_word x n tag le nz (by omega) early
  have pre : i<56 := by
    apply Classical.byContradiction
    intro h
    exact dark (slot_dark _ (by omega))
  unfold rayWord
  by_cases rise : i=55
  · apply after_blanks (by omega)
    intro k small
    rw [show 64*j+i+k+1=64*j+(i+k+1) by omega,sample_at tag le (by omega)]
    exact slot_dark _ (by omega)
  apply after_one (by omega)
  rw [Nat.add_assoc,sample_at tag le (by omega)]
  simp [slot,show ¬i+1<11 by omega,nz,show i+1<56 by omega]

theorem program_read (x n : Nat) (tag : Nat → Fin 4) {d q : Nat}
    (lt : d<80+64*n) (h : power d q = program x n tag >>> d) :
    observe q=scheduled n tag d ∧ (q%512=167 ↔ scheduled n tag d≠0) := by
  by_cases le : d/64≤n
  · have a := at_slot x n tag (i:=d%64) le (by omega)
    rw [show 64*(d/64)+d%64=d by omega] at a
    change Match q (scheduled n tag d)
    rw [read_path _ _ _ lt h]
    simpa only [rayWord,scheduled,le,and_true] using a
  have b := program_bit x n tag lt h
  rw [sample,if_neg le,Nat.testBit_zero,decide_eq_false_iff_not] at b
  rw [scheduled,if_neg (by omega)]
  exact miss (by omega)

end Rule30.Double.Pulse
