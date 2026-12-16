import Rule30.WatchHeadCanalMeterThirteenCycleAlarm

/-! The three fixed local views drain in their ordinary order.
The output clock needs no phase counter. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Data Start Port)

variable {x : Row} {y : Nat → Row} {p : Data} {j : Nat}

theorem fromZero (q : ∀i<date j+5,y i (-3)=beat 3 i) (a : Fire (y (date j+5)))
    (h : ∀i,y (date j+5+i)=run (y (date j+5)) i) :
    zero (y (date j+5))=solo ∧ one (y (date j+12))=[false] ∧
      two (y (date j+13))=[] ∧ Miss y (date j+13) := by
  have b (t : Nat) (l : t<date j+12) : y t (-3)=beat 3 t := by
    by_cases e : t<date j+5
    · exact q t e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [h,show date j+5=13*(j+1) by unfold date;omega,period]
    rw [←show date j+5=13*(j+1) by unfold date;omega]
    exact intact a (by omega)
  refine ⟨by rw [zero,a.2];rfl,finish b ?_ ?_⟩
  · rw [show date j+12=date j+5+7 by omega,h]
    exact a.write
  rw [show date j+13=date j+5+8 by omega,show date j+12=date j+5+7 by omega,h,h]
  rfl

theorem fromTwo (q : ∀i<date j,y i (-3)=beat 3 i) (a : Port (y (date j)) true)
    (h : ∀i,y (date j+i)=run (y (date j)) i) : Stop y j ∧ Miss y (date j+13) := by
  have b (t : Nat) (l : t<date j+5) : y t (-3)=beat 3 t := by
    by_cases e : t<date j
    · exact q t e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
    rw [h]
    exact ((a.send.1.1 k (by omega)).1.phase (u:=11+(date j+k)) (by unfold date;omega)) 3
  have f : Fire (y (date j+5)) := by rw [h];exact a.send.2
  obtain ⟨u,v,w,g⟩ := fromZero b f (fun i => by rw [Nat.add_assoc,h,h,run_add])
  exact ⟨⟨portValue a,u,v,w⟩,g⟩

theorem stopped (a : Start x p) (q : Data) :
    let y := Two.path x q (true,true)
    Stop y 0 ∧ Miss y 21 := by
  apply fromTwo (j:=0)
  · intro i l
    exact (a.before q (true,true) (by change _<13;exact Nat.lt_trans l (by decide))).1 3
  · exact (a.flow q (true,true) (t:=8) (by decide) (by decide)).port
  exact fun i => Two.future _ _ _ (by decide) i

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
