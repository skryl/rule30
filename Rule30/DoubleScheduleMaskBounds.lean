import Rule30.DoubleScheduleMask

/-!
A 16-entry table can hold C constant for 16 successive commands.
The next visit to the same phase sees opposite B parity. B can
hold only at phase zero, where one table bit determines whether
a simultaneous zero can persist.
-/
namespace Rule30.Double

/-- Delay B by i full controller periods and C by j. Either delay
may be negative. The low parities of both counters are unchanged. -/
def State.delay (s : State) (i j : Int) : State := ⟨s.a,s.b+30*i,s.c+16*j⟩

/-- A phase and a separate linear scale for each input. -/
def State.pulse (i j : Int) : State := ⟨2,30*i,16*j⟩

namespace Mask

theorem delay_atTime (m : Table) (s : State) (i j t : Int) :
    atTime m (s.delay i j) t=(atTime m s t).delay i j := by
  have e (r : State) : r.delay i j = r.shift (15*i) (16*j) := by
    simp only [State.delay,State.shift]
    congr 1 <;> omega
  rw [e,e,atTime_shift]

theorem delay_b (m : Table) (s : State) (i j t : Int) :
    (atTime m (s.delay i j) t).b=(atTime m s (t-32*i)).b := by
  rw [delay_atTime,show t-32*i=t+32*(-i) by omega,← atTime_add,atTime_block]
  simp only [State.delay]
  omega

theorem delay_c (m : Table) (s : State) (i j t : Int) :
    (atTime m (s.delay i j) t).c=(atTime m s (t-32*j)).c := by
  rw [delay_atTime,show t-32*j=t+32*(-j) by omega,← atTime_add,atTime_block]
  simp only [State.delay]
  omega

theorem delay_parity (m : Table) (s : State) (i j t : Int) :
    let x := atTime m (s.delay i j) t
    let y := atTime m s t
    x.a=y.a ∧ x.b%2=y.b%2 ∧ x.c%2=y.c%2 := by
  dsimp only
  rw [delay_atTime]
  simp only [State.delay,true_and]
  omega

private theorem hold_b (m : Table) (s : State) (h : (step m s).b=s.b) :
    s.a=0 := by
  by_cases a : s.a=0
  · exact a
  simp only [step,State.next,if_neg a] at h
  omega

private theorem complementary (m : Table) (s : State) :
    (step m s).c ≠ s.c ∨
    (step m (atTime m s 16)).c ≠ (atTime m s 16).c := by
  have h := step16 m s
  rw [← atTime_nat,show (↑(16:Nat):Int)=16 by decide] at h
  have p : (atTime m s 16).p=(!s.p) := by
    by_cases e : s.b%2=1 <;> simp [State.p,h.2,e] <;> omega
  simp only [step,h.1,p]
  cases s.p <;> cases m s.a <;> simp <;> omega

theorem dwell (m : Table) (s : State) :
    lastB m s ≤ firstB m s+1 ∧ lastC m s ≤ firstC m s+16 := by
  constructor
  · by_cases h : lastB m s ≤ firstB m s+1
    · exact h
    let i := firstB m s
    have zero (t : Int) (lo : i ≤ t) (hi : t ≤ i+2) : (atTime m s t).b=0 :=
      ((b_interval m s).2 _).mpr ⟨lo,by unfold i at hi; omega⟩
    have a := hold_b m (atTime m s i)
      (by rw [← atTime_succ,zero (i+1) (by omega) (by omega),zero i (by omega) (by omega)])
    have b := hold_b m (atTime m s (i+1))
      (by rw [← atTime_succ,zero (i+1+1) (by omega) (by omega),zero (i+1) (by omega) (by omega)])
    rw [atTime_succ] at b
    change State.down (atTime m s i).a=0 at b
    rw [a] at b
    exact False.elim ((by decide : State.down 0≠0) b)
  · by_cases h : lastC m s ≤ firstC m s+16
    · exact h
    let i := firstC m s
    have zero (t : Int) (lo : i ≤ t) (hi : t ≤ i+17) : (atTime m s t).c=0 :=
      ((c_interval m s).2 _).mpr ⟨lo,by unfold i at hi; omega⟩
    have e := complementary m (atTime m s i)
    rw [atTime_add,← atTime_succ,← atTime_succ] at e
    rw [zero (i+1) (by omega) (by omega),zero i (by omega) (by omega),
      zero (i+16+1) (by omega) (by omega),zero (i+16) (by omega) (by omega)] at e
    omega

theorem dwell_sharp :
    let m : Table := fun a => decide (a.val%2=0)
    let s : State := ⟨15,0,0⟩
    firstC m s=0 ∧ lastC m s=16 := by
  let m : Table := fun a => decide (a.val%2=0)
  let s : State := ⟨15,0,0⟩
  have h : (atTime m s 0).c=0 ∧ (atTime m s 16).c=0 := by decide +kernel
  rw [(c_interval m s).2,(c_interval m s).2] at h
  have := (dwell m s).2
  change firstC m s=0 ∧ lastC m s=16
  omega

theorem joint_unique {m : Table} (bit : m 0=true) {s : State} {i j : Int}
    (hi : (atTime m s i).tag=3) (hj : (atTime m s j).tag=3) : i=j := by
  have after (t : Int) (h : (atTime m s t).tag=3) : (atTime m s (t+1)).tag≠3 := by
    rw [atTime_succ,ne_eq,State.tag_three]
    obtain ⟨b,c⟩ := (State.tag_three _).mp h
    intro z
    have a := hold_b m (atTime m s t) (z.1.trans b.symm)
    have e := z.2
    simp [step,State.p,a,b,c,bit] at e
  have a := after i hi
  have b := after j hj
  rw [ne_eq,joint_interval] at a b
  rw [joint_interval] at hi hj
  omega

theorem joint_repeat {m : Table} (bit : m 0=false) :
    (atTime m ⟨0,0,0⟩ 0).tag=3 ∧ (atTime m ⟨0,0,0⟩ 1).tag=3 := by
  simp [State.tag_three,step,State.next,State.p,bit]

theorem joint_unique_iff (m : Table) :
    (∀ (s : State) (i j : Int),
      (atTime m s i).tag=3 → (atTime m s j).tag=3 → i=j) ↔ m 0=true := by
  constructor
  · intro h
    cases e : m 0 with
    | false => exact False.elim ((by decide : (0:Int)≠1)
        (h _ _ _ (joint_repeat e).1 (joint_repeat e).2))
    | true => rfl
  · exact fun bit _ _ _ => joint_unique bit

/-- B has exactly one zero at the selected date, independent of the table. -/
theorem pulse_b (m : Table) (i j t : Int) :
    (atTime m (State.pulse i j) t).b=0 ↔ t=32*i := by
  let s := State.pulse i j
  have h : (atTime m s (32*i-1)).b≠0 ∧ (atTime m s (32*i)).b=0 ∧
      (atTime m s (32*i+1)).b≠0 := by
    rw [atTime_pred,atTime_succ,atTime_block]
    simp [s,State.pulse,prev,step,State.next,State.prev,State.up]
  rw [ne_eq,(b_interval m s).2,(b_interval m s).2,ne_eq,(b_interval m s).2] at h
  change (atTime m s t).b=0 ↔ t=32*i
  rw [(b_interval m s).2]
  omega

/-- C may stay zero for several commands, but its zero interval
cannot contain two different multiples of 32. -/
theorem pulse_c (m : Table) (i j k : Int) :
    (atTime m (State.pulse i j) (32*k)).c=0 ↔ k=j := by
  rw [atTime_block]
  simp only [State.pulse]
  omega

theorem pulse_joint (m : Table) (i j t : Int) :
    (atTime m (State.pulse i j) t).tag=3 ↔ t=32*i ∧ i=j := by
  rw [State.tag_three,pulse_b]
  by_cases e : t=32*i
  · rw [e,pulse_c]
  · simp [e]

end Mask
end Rule30.Double
