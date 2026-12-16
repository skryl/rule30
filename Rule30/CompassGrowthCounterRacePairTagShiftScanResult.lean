import Rule30.CompassGrowthCounterRacePairTagShiftScanShape

/-!
All remaining items on a dying computation are readable from
a single current row, including the generated run and the final
empty tape. The same test works on the live approach through
its first pair of shifted reads. This is a storage measurement
separate from the nine stationary command and detector sites.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Scan

variable {n k i : Nat} {z : Row}

private theorem plain_action (i a : Nat) :
    display (key i) (aligned i) a none=prepend i (full a) := by
  rcases show i%2=0 ∨ i%2=1 by omega with e|e <;>
    simp [display,key,aligned,e,prepend,group]

private theorem pending_action (i a u : Nat) :
    display (key i) (aligned i) a (some u)=
      prepend i (pairs (markAt u) (turn (a-markAt u))) := by
  rcases show i%2=0 ∨ i%2=1 by omega with e|e <;>
    simp [display,key,aligned,e,prepend,group]

theorem unshifted (l : i≤8*block n) :
    Reads (run (board.row (finite n)) (elapsed i)) (source (finite n) i).tape := by
  obtain ⟨r,v,p,f⟩ := east_view l (sample_pulse l) (fun _ _ => rfl)
  rw [prepared_dry,←run_add,time]
  apply read_of (r:=r)
  change decode (sample n i) r=_
  rw [decode,p]
  simp only [Option.map]
  rw [f,west_empty l,plain_head l,sample_pulse l,plain_action,plain l]

theorem live_approach (h : k≤n) (l : i≤4*block k+1) :
    Reads (run (board.row (extra n k)) (elapsed i)) (source (extra n k) i).tape := by
  obtain ⟨r,v,p,f⟩ := count_before h l
  rw [prepared_wet h,←run_add,time]
  apply read_of (r:=r)
  change decode (active n k i) r=_
  rw [decode,p]
  simp only [Option.map]
  rw [f,marked_head h,active_pulse h]
  by_cases b : i<4*block k
  · obtain ⟨u,e,g⟩ := present h b
    rw [e,if_pos b,pending_action,g,before_shift h b]
  rw [if_neg b]
  have m : block k≤block n := by unfold block;omega
  have e := arrive n k
  rcases show i=4*block k ∨ i=4*block k+1 by omega with rfl|rfl
  · rw [e,key,aligned,if_pos (by omega),decide_eq_true (by omega),
      show left n (4*block k)=2*(block n-block k)+block k by unfold left;omega]
    rfl
  rw [source] at e
  rw [source,plus _ (4*block k) 1,e,key,aligned,if_neg (by omega),decide_eq_false (by omega),
    show left n (4*block k+1)=2*(block n-block k)+block k by unfold left;omega]
  rfl

theorem entire (n i : Nat) (l : i≤8*block n) :
    let z := run (board.row (finite n)) (elapsed i)
    let w := (source (finite n) i).tape
    Reads z w ∧ (w=[] ↔ detector.fires z) ∧ (w≠[] → w.head?=some (!z 8)) := by
  have p := (finite_command l).check
  exact ⟨unshifted l,p.2,p.1⟩

end Scan

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
