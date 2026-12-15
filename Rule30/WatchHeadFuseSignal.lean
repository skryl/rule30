import Rule30.WatchHeadFuseGate

/-!
The first appearance of the nine-bit word at sites −6 through 2
is exactly one output interval after the first qualifying visit.
No external clock or saved data are arguments of this detector.
-/
namespace Rule30.HeadFuse
open Packet Ruler Plan.Packed

theorem check (u b : Bool) :
    (∀ k : Fin 9, (report u b).testBit k.val=port.testBit k.val) ↔ (u && b)=true := by
  decide +revert +kernel

theorem meaning {x : Row} {u b : Bool} (h : Has x (-6) 9 (report u b)) :
    sensor.fires x ↔ (u && b)=true := by
  rw [detects,←check]
  constructor
  · intro e k
    rw [h k.val k.isLt,e k.val k.isLt]
  intro e k l
  rw [←h _ l]
  exact (e ⟨k,l⟩).symm

theorem inserted (p : Track) (n : Nat) (h : Ready p n) (b : Bool) :
    sensor.fires (run (put (visit p n 2) b) 13) ↔ ((p n).u && b)=true :=
  meaning (diagnostic p n h b)

theorem usesWrite (p : Track) (n : Nat) (h : Ready p n) :
    sensor.fires (run (row p) (time n)) ↔ ((p n).u && visit p n 2 (-13))=true :=
  meaning (passage p n h)

theorem alert (p : Track) (n : Nat) (h : Ready p n) :
    sensor.fires (run (row p) (time n)) ↔ (p n).high=true := by
  rw [usesWrite _ _ h,written _ _ h,Pair.high]
  cases (p n).u <;> cases (p n).d <;> decide

theorem before (p : Track) (n : Nat) (h : Ready p n) (t : Nat)
    (l : t<time n) : ¬sensor.fires (run (row p) t) := by
  rw [detects]
  intro f
  by_cases s : t<240*n
  · apply portClean p (t%15) (by omega) (-6-↑t)
    intro k a
    rw [←later _ _ h t _ (by unfold ray;omega),frame,
      show -6-↑t+↑k+↑t= -6+↑k by omega]
    exact f k a
  let u := t-240*n
  have r : t=240*n+u := by unfold u;omega
  have z : u<15 := by unfold time at l;omega
  apply portClean p u z (ray n+9-↑u)
  intro k a
  rw [←station _ _ h u _ (by omega),←r,frame,
    show ray n+9-↑u+↑k+↑t= -6+↑k by unfold ray;omega]
  exact f k a

theorem capture (p : Track) (n : Nat) (h : Ready p n) (a : (p n).high=true) :
    sensor.fires (run (row p) (time n)) ∧
    ∀ t<time n,¬sensor.fires (run (row p) t) := ⟨(alert p n h).mpr a,before _ _ h⟩

theorem noHit (p : Track) (h : ∀ i,(p i).high=false) (t : Nat) (j : Int) :
    ¬signal.present (row p) t j := by
  rw [visible]
  intro f
  apply portClean p (t%15) (by omega) (j-↑t)
  intro k a
  have g : Ready p (slot (j-↑t)+1) := fun i _ => h i
  rw [←later _ _ g t _ (by unfold ray slot;omega)]
  exact f k a

theorem found (q : Tape) :
    sensor.eventually (row (load q)) ↔ ∃ n,(q n).high=true := by
  constructor
  · rintro ⟨t,a⟩
    by_cases e : ∃ n,(q n).high=true
    · exact e
    have r (n : Nat) : (q n).high=false := by
      cases b : (q n).high
      · rfl
      exact False.elim (e ⟨n,b⟩)
    exact False.elim (before _ (t+1) (ready q _ (fun n _ => r n)) t (by unfold time;omega) a)
  rintro ⟨m,b⟩
  obtain ⟨n,_,h,g⟩ := earliest _ _ b
  exact ⟨_,(capture _ _ h g).1⟩

end Rule30.HeadFuse
