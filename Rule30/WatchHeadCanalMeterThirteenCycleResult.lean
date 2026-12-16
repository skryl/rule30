import Rule30.WatchHeadCanalMeterThirteenCycleTrial

/-! Exact emptiness on a bounded autonomous cyclic-tag family.
The tape display uses the shared schedule. The alarm does not. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
open Two (Start Data)
variable {p : Data} {x : Row} {k : Nat}

private theorem positive (h : Two.positive p=true) : p=(true,true) := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> first | rfl | contradiction

theorem assigned (a : Start x p) (q r : Data) :
    ((∃t,alarm (Two.path x q r) t) ↔ halt r) ∧
      ∀k,8≤k → Covers r k → readAt (Two.path x q r) k=(current r k).tape := by
  rw [outcome]
  cases h : Two.positive r
  · have w := waiting a q h
    exact ⟨iff_of_false (fun ⟨i,v⟩ => w.silent i v) (by decide),fun _ l _ => w.read h l⟩
  obtain rfl := positive h
  obtain ⟨u,v⟩ := stopped a q
  exact ⟨iff_of_true ⟨_,v.2.2.2.1⟩ rfl,
    fun _ l s => u.read l (s.resolve_right (by decide))⟩

theorem feedRead (a : Start x p) (q : Data) (u : 1≤k) (l : Covers q k) :
    readAt (feed x q) k=(current q k).tape := by
  by_cases e : k<8
  · rw [readAt,time,if_pos e,tape,if_pos e]
    exact boot a q u e
  exact (assigned a q q).2 _ (by omega) l

theorem aligned (a : Start x p) : Aligned (run x) p := by
  intro i h
  cases i with
  | zero => exact init a
  | succ i =>
    rw [←a.genuine]
    exact feedRead a p (by omega) h

theorem active (a : Start x p) (h : ¬halt p) : Waiting (run x) := by
  rw [←a.genuine]
  exact waiting a p (Bool.eq_false_iff.mpr fun e => h ((outcome p).mpr e))

theorem exhausted (a : Start x p) (h : halt p) :
    Stop (run x) 0 ∧ Miss (run x) 21 ∧
      FirstAt (fun k => CTS.halted (current p k)) 11 ∧ time 11=21 := by
  obtain rfl := positive ((outcome p).mp h)
  rw [←a.genuine]
  obtain ⟨u,v⟩ := stopped a (true,true)
  exact ⟨u,v,⟨terminal.2.2.2,early _⟩,rfl⟩

theorem correct (a : Start x p) :
    Aligned (run x) p ∧ ((∃t,alarm (run x) t) ↔ halt p) ∧
      (¬halt p → Waiting (run x)) ∧
      (halt p → FirstAt (fun k => CTS.halted (current p k)) 11 ∧
        Miss (run x) (time 11)) := by
  have e := (assigned a p p).1
  rw [a.genuine] at e
  refine ⟨aligned a,e,active a,fun h => ?_⟩
  obtain ⟨_,d,b,c⟩ := exhausted a h
  exact ⟨b,by rw [c];exact d⟩

theorem result (p : Data) :
    Aligned (run (Two.source p)) p ∧
    ((∃t,alarm (run (Two.source p)) t) ↔ halt p) ∧
    (¬halt p → Waiting (run (Two.source p))) ∧
    (halt p → FirstAt (fun k => CTS.halted (current p k)) 11 ∧
      Miss (run (Two.source p)) (time 11)) :=
  correct (Two.mounted p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen.Cycle
