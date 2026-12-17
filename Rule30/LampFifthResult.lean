import Rule30.LampFifthAlarm
import Rule30.LampFifthLimit

/-!
Every low transfer after the first two rounds is sensitive to a
just-completed change of the command cell two rounds earlier. Neither
the detector nor the computation needs to locate that change. The
comparison date only identifies its cause in a separate experiment.
-/
namespace Rule30.Quick.LampFifth

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

variable {x : Nat}

/-- An exact description in ordinary ticks. It includes low
transfers next to recovery rounds and permits earlier alarms. -/
theorem reports (h : Ready x) (t : Nat) (l : 23≤t) :
    alarm.fires (run (row x) t) ↔
      ∃ j, t=8*j+23 ∧ Cause (run (row x) (8*j)) := by
  constructor
  · intro a
    obtain ⟨n,d,p⟩ := (h.reports t).mp a
    obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
    refine ⟨j,by omega,?_⟩
    rw [h.round]
    exact cause (h.stable j) p
  rintro ⟨j,rfl,p⟩
  rw [run_add]
  exact p.alarm.1

/-- Each interval of 1,208 ordinary ticks contains the beginning
of a complete comparison. The alarm itself follows 23 ticks later. -/
theorem window (h : Ready x) (t : Nat) :
    ∃ r, t≤r ∧ r<t+1208 ∧ Cause (run (row x) r) ∧
      alarm.fires (run (row x) (r+23)) := by
  obtain ⟨n,l,b,d⟩ := LampNand.recurring false h ((t+7)/8+2)
  change n≤(t+7)/8+2+150 at b
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  have q : Cause (run (row x) (8*j)) := by
    rw [h.round]
    exact cause (h.stable j) ((LampNand.zero_iff _).mp d)
  exact ⟨8*j,by omega,by omega,q,by rw [run_add];exact q.alarm.1⟩

/-- On standard inputs the rightmost one continues to move east.
The same control event and the fixed alarm recur indefinitely. -/
theorem growing (w : List Bool) (n : Nat) :
    ∃ j, n≤j ∧ j≤n+150 ∧
      let v := run (code.row (w++[true])) (8*j)
      Cause v ∧ v (3+↑(w.length+8*j))=true ∧ ∀ i>w.length+8*j, v (3+↑i)=false := by
  have h := ready (w++[true])
  obtain ⟨i,l,b,d⟩ := LampNand.recurring false h (n+2)
  change i≤n+2+150 at b
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := ⟨i-2,by omega⟩
  refine ⟨j,by omega,by omega,?_,high w j⟩
  rw [encoded,h.round]
  exact cause (h.stable j) ((LampNand.zero_iff _).mp d)

/-- The four dates of enabled triples cannot cover recovery as
well. On word 312 only the first tick can restore the site's
previous value while keeping both intermediate writes high. -/
theorem firstRequired :
    Ready 312 ∧ mark (Quick.next (Quick.next 312))=true ∧ choose (row 312)=1 ∧
    ∀ t, 1≤t → t≤7 → Can (row 312) 5 t → t=1 := by
  have h : Ready 312 := by decide
  have q : ∀ k : Fin 8, 1≤k.val → works 312 4 k.val=true → k.val=1 := by decide +kernel
  refine ⟨h,by decide +kernel,rfl,?_⟩
  intro t l r f
  exact q ⟨t,by omega⟩ l ((works_iff h 4 r).mpr f)

end Rule30.Quick.LampFifth
