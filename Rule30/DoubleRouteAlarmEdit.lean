import Rule30.DoubleRouteAlarmReset

/-!
Changing only the data target can reverse a strict comparison. This
covers every future tick of the modified orbit, including the entire
terminal tail.
-/
namespace Rule30.Double.Route.Toffoli.Alarm
open Rotor.Front.Pair.Compass

private theorem edit_quiet {v : Nat} (h : Four.Signed.alarm.fires (seed v)) (t : Nat) :
    ¬detector.fires (run (edit (seed v)) t) := by
  have same (k : Nat) (i : Int) (l : i+k<71) :
      run (edit (seed v)) k i=run (seed v) (65+k) i := by
    rw [run_add]
    apply light_cone
    intro j _ g
    rw [edit,put,if_neg (by omega)]
  by_cases early : t<5
  · intro hit
    apply silent h (65+t)
    rw [fires] at hit ⊢
    exact fun i hi => (same t i (by omega)).symm.trans (hit i hi)
  obtain ⟨k,rfl⟩ : ∃ k, t=5+k := ⟨t-5,by omega⟩
  rw [run_add]
  have f := (Four.Signed.alarm.iff _).mp h
  have a : v.testBit 0=true := (seed.low v 0).symm.trans (f 0 (by decide))
  have b : v.testBit 1=true := (seed.low v 1).symm.trans (f 1 (by decide))
  have r : Quick.Ready v := by simp [Quick.Ready,a,b]
  have next := Quick.Decade.claim (Quick.Decade.stable r 6)
  apply silent_like (v:=Quick.Decade.round v 7) next.2.1 next.2.2.1
  intro i hi
  rw [same 5 i (by omega),show 65+5=10*7 by decide]
  unfold seed
  rw [Switch.translate,Quick.Decade.full r]

variable (w d : Bool) (i j : Nat)

private theorem at_end :
    ∃ v, run (row w d i j) (lastTick i j)=seed v ∧ Four.Signed.alarm.fires (seed v) := by
  refine ⟨_,?_,(stored (mask w d)).terminal_marked (mask w d) (source i j)⟩
  rw [row,install,Compiler.install,world.after,
    show 64* -Mask.last (mask w d) (source i j)+↑(lastTick i j)=0 by
      rw [last_date];unfold lastTick;omega,world.zero]

private theorem edit_late (ne : i≠j) (t : Nat) (late : lastTick i j≤firstTick i j+120+t) :
    ¬detector.fires (run (edit (report w d i j)) t) := by
  let k := lastTick i j-(firstTick i j+120)
  let x := report w d i j
  have date : lastTick i j=firstTick i j+65+k+55 := by
    unfold k firstTick lastTick;omega
  have low (u : Nat) (p : 0<u) (l : u<65+k) : run x u 0=false :=
    gap_low w d i j p (by omega)
  have one : run x 65 1=true :=
    pinned (strip w d i j) (nonjoint i j ne) (fun z p l => low _ p (by
      have : 0<k := by unfold k firstTick lastTick;omega
      omega))
  have held := shield (x:=run x 65) (y:=edit x)
    (fun i hi => by rw [edit,put,if_neg (by omega)]) ⟨one,one⟩ k
    (fun z hz => by rw [← run_add];exact low _ (by omega) (by omega))
  have start : run (row w d i j) (firstTick i j)=x := arrives w d i j
  have bright (u : Nat) (l : u<45) : run (run (run x 65) k) u 0=true := by
    rw [← start,← run_add,← run_add,← run_add]
    exact high w d i j (by omega) (by omega) (by omega)
  obtain ⟨v,z,h⟩ := at_end w d i j
  rw [date,run_add,run_add,run_add,start] at z
  rw [show t=k+(t-k) by omega,run_add]
  exact final_pulse held.1 bright z h _

/-- All firing times after a flip of just the site written at +65.
Time zero here is the edited row. -/
theorem edited (t : Nat) :
    detector.fires (run (edit (report w d i j)) t) ↔
      i<j ∧ w=true ∧ d=false ∧ t=72 := by
  by_cases eq : i=j
  · obtain ⟨v,z,h⟩ := at_end w d i j
    rw [show lastTick i j=firstTick i j by unfold firstTick lastTick;omega,
      firstTick,arrives] at z
    rw [z]
    exact iff_of_false (edit_quiet h t) (by omega)
  by_cases l : lastTick i j≤firstTick i j+120+t
  · exact iff_of_false (edit_late w d i j eq _ l) (by unfold firstTick lastTick at l;omega)
  have e : tag i j=1 ↔ i<j := by
    unfold tag
    split
    · simp;omega
    split <;> simp <;> omega
  rw [altered (strip w d i j) (nonjoint i j eq) t
    (fun z p u => gap_low w d i j p (by omega)),e]

end Rule30.Double.Route.Toffoli.Alarm
