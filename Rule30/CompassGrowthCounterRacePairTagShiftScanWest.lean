import Rule30.CompassGrowthCounterRacePairTagShiftScanEdge

/-!
While the extra zero is pending in the original input, the
rightmost discrepancy of the western field approaches site zero.
The distance gives its location in the remaining queue. The
eastern measurement bounds the whole western search, including
the case of a completely unmarked input.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan

def active (n k i : Nat) := run (wet n k) (date i)
def place (k i : Nat) := 2*block k-(i+1)/2
def front (k i : Nat) := right (k+1)+↑(date i)

variable {n k i : Nat} {j : Int}

theorem side (n k i : Nat) :
    Rightmost (active n k i) (sample n i) (front k i) := by
  have a : Rightmost (wet n k) (dry n) (right (k+1)) := by
    constructor
    · rw [wet,Race.seed,if_pos (by unfold right change;omega),
        dry,upper,if_pos (by unfold right change head;omega)]
      have e := (leftFront (k+1) (t:=0) (Nat.zero_le _)).1
      rw [run,run,Int.natCast_zero,Int.add_zero] at e
      exact e
    intro q l
    exact above _ _ 0 (by omega)
  exact a.after _

theorem sample_pulse (l : i≤8*block n) : pulse (sample n i)=key i := by
  have h := (finite_command l).gate
  rw [prepared_dry,←run_add,time] at h
  exact h

theorem active_pulse (h : k≤n) (i : Nat) : pulse (active n k i)=key i := by
  have g := (extra_command h i).gate
  rw [prepared_wet h,←run_add,time] at g
  exact g

private theorem left_match (l : i≤8*block n) (h : j≤0) :
    sample n i j=ref (key i) j := by
  rw [phase_at]
  exact before _ _ (by unfold head amount date slot;unfold block at l;omega)

theorem west_empty (l : i≤8*block n) (r : Nat) :
    seek (west (sample n i)) r=none := by
  apply empty
  intro u _
  rw [west,sample_pulse l,left_match l (by omega)]
  simp

theorem present (h : k≤n) (l : i<4*block k) :
    ∃u,seek (west (active n k i)) (reach (left n i))=some u ∧ markAt u=place k i := by
  let u := (-front k i).toNat
  have e : front k i<0 := by
    unfold front right change date slot
    unfold block at l
    omega
  have f : -↑u=front k i := by unfold u;omega
  have b : i≤8*block n := by unfold block at *;omega
  have a := side n k i
  refine ⟨u,found ?_ ?_ ?_,?_⟩
  · intro r g
    rw [west,active_pulse h,a.2 _ (by omega),left_match b (by omega)]
    simp
  · rw [west,active_pulse h,f,←left_match b (by omega)]
    exact bne_iff_ne.mpr a.1
  · unfold reach left
    unfold front right change date slot at f
    unfold block at *
    omega
  unfold markAt place
  unfold front right change date slot at f
  unfold block at *
  omega

theorem count_before (h : k≤n) (l : i≤4*block k+1) :
    ∃r v,seek (east (active n k i)) r=some v ∧
      mass (pulse (active n k i)) v=left n i := by
  refine east_view (by unfold block at *;omega : i≤8*block n) (active_pulse h i) ?_
  intro j p
  exact (side n k i).2 j (by unfold front right change date slot;unfold block at l;omega)

theorem plain_head (l : i≤8*block n) : read (sample n i)=aligned i := by
  by_cases e : i=8*block n
  · subst i
    have a := (fires _).mp (finite_result n).2.2.2.2.1
    rw [read,sample,a.2.2.1,aligned,decide_eq_true (by omega)];rfl
  exact Option.some.inj (((finite_exact l).head (finite_live (by omega))).symm.trans
    (finite_head (by omega)))

theorem marked_head (h : k≤n) (i : Nat) :
    read (active n k i)=if i<4*block k then aligned i else !aligned i :=
  Option.some.inj (((extra_exact h i).head (extra_live _ _ _)).symm.trans (extra_head n k i))

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
