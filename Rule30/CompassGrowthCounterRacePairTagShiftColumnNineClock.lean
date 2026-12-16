import Rule30.CompassGrowthCounterRacePairTagShiftColumnNine

/-!
Check both receivers on all eleven phases of the initial and
final periodic words, every straddling window of every transition,
and the exact end of a terminating computation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

def spanWord (w : Way) (p : Nat) :=
  if p<25 then changeWord w p else steadyBit (p-22)

def fastStart (n : Nat) := Scan.Early.endAt n+4

variable {t n k i T : Nat} {w : Way} {f : Signal}

theorem nine_dry (l : t<fastStart n) : normal (line (dry n)) t := by
  by_cases b : t+11≤Scan.Early.endAt n+9
  · exact normal_periodic (fun _ h => start_bit (by omega))
  unfold fastStart at l
  have e : t=Scan.Early.endAt n-1 ∨ Scan.Early.endAt n≤t := by omega
  rcases e with e|e
  · apply normal_periodic
    intro j h
    by_cases u : t+j≤Scan.Early.endAt n+9
    · exact start_bit u
    have g : t+j=Scan.Early.endAt n+10 := by
      unfold Scan.Early.endAt amount at *;omega
    rw [g,final_bits (by decide),finalWord,if_neg (by decide),cyclic,cyclic]
    apply Queue.Flare.same;unfold Scan.Early.endAt;omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  have a := (by unfold normal paired;decide +kernel : ∀j : Fin 4,normal finalWord j.val)
    ⟨r,by omega⟩
  apply normal.matching a (by unfold Scan.Early.endAt;dsimp;omega)
  intro j h
  rw [Nat.add_assoc];exact final_bits (by omega)

theorem nine_end (n : Nat) : paired (line (dry n)) (fastStart n) 3 := by
  apply paired.matching (g:=finalWord) (u:=4) (by unfold paired;decide +kernel)
  intro j h
  rw [fastStart,Nat.add_assoc];exact final_bits (by omega)

private theorem finite_cases (w : Way) (i : Fin 17) :
    normal (spanWord w) (8+i.val) := by
  cases w <;> unfold normal paired <;> decide +revert +kernel

theorem Steady.both (h : Steady f T w) (t : Nat) : normal f t := by
  have p := h.start
  by_cases l : t+14<T
  · apply normal_periodic
    intro j u
    rw [h.pre _ (by omega),prior_bit p (by omega)]
    cases w <;> simp [beforeTurn,show ¬T-(t+j)≤3 by omega,show T-(t+j)≠1 by omega]
  by_cases g : T+3≤t
  · have a := (by unfold normal paired;decide +kernel : ∀i : Fin 11,normal steadyBit i.val)
      ⟨t%11,by omega⟩
    apply normal.matching a (by dsimp;omega)
    intro j b
    rw [show t+j=T+(t+j-T) by omega,h.settled (t+j-T) (by omega),steadyBit,steadyBit,
      show (t+j-T)%11=(t%11+j)%11 by omega]
  let r := t+14-T
  have b := finite_cases w ⟨r,by unfold r;omega⟩
  dsimp only at b
  apply normal.matching b (by unfold r;omega)
  intro j a
  rw [spanWord]
  by_cases c : t+j<T
  · rw [h.pre _ c,if_pos (by unfold r;omega),changeWord,if_pos (by unfold r;omega),
      show 22-(8+r+j)=T-(t+j) by unfold r;omega]
  have d : t+j=T+(8+r+j-22) := by unfold r;omega
  rw [d]
  by_cases u : 8+r+j<25
  · rw [if_pos u,changeWord,if_neg (by unfold r at *;omega),h.post _ (by omega)]
  rw [if_neg u,h.settled _ (by omega)]

theorem nine_low (h : k≤n) (l : t<fastStart n) :
    normal (column (remove n k)) t := by
  have u := (switch_date k).1
  by_cases e : change (k+1)≤t
  · apply normal.matching (nine_dry l) rfl
    intro j _
    rw [column,(switch h (by omega : issue (2*block k)≤t+j)).2];rfl
  by_cases b : t+11<change (k+1)
  · apply normal.matching ((stable_mark h).both t) rfl
    intro j f
    dsimp only [column,remove]
    rw [Guard.splice,if_pos (by omega)];rfl
  let d := change (k+1)-t
  have m : 1≤d ∧ d≤11 := by unfold d;omega
  have r : normal releaseWord (22-d) := by
    have a := (by unfold normal paired;decide +kernel :
      ∀v : Fin 11,normal releaseWord (21-v.val)) ⟨d-1,by omega⟩
    dsimp only at a
    rw [show 21-(d-1)=22-d by omega] at a
    exact a
  have p := (marker h).start
  apply normal.matching r (by unfold d;omega)
  intro j a
  rw [releaseWord]
  by_cases o : t+j<change (k+1)
  · have q : column (remove n k) (t+j)=line (wet n k) (t+j) := by
      dsimp only [column,remove]
      rw [Guard.splice,if_pos (by omega)];rfl
    rw [if_pos (by unfold d;omega),q,(marker h).pre _ o,
      show 22-(22-d+j)=change (k+1)-(t+j) by unfold d;omega]
  rw [if_neg (by unfold d;omega),column,(switch h (by omega : issue (2*block k)≤t+j)).2]
  change line (dry n) (t+j)=_
  rw [start_bit (by
    unfold change at e;unfold Scan.Early.endAt amount;omega),cyclic,cyclic]
  apply Queue.Flare.same
  unfold d;omega

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
