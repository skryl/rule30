import Rule30.CompassBellApertureSevenPatch

/-!
Exact synchronization on both sides of the decision. In the silent
case there is a new generated CTS frame indefinitely far along the
run. On late positive cases, the first marked bit can be arbitrarily
far out as well.
-/
namespace Rule30.Watched.Control.Seven.Edge

variable {w : List Bool} {d : Nat}

theorem matchingSteps (h : ∀ i≤d, ¬alarm.fires (run (stripe.row w) i)) :
    ∀ i<d,requested w i=false := by
  rw [encoded] at h
  induction d with
  | zero => intro i l;omega
  | succ d ih =>
    have e := ih (fun i l => h i (by omega))
    intro i l
    by_cases u : i=d
    · subst i
      apply Bool.eq_false_iff.mpr
      intro a
      exact h (d+1) (Nat.le_refl _) ((nextAlarm (quiet w d e)).mpr a)
    exact e i (by omega)

theorem synchronized (h : ∀ i≤d, ¬alarm.fires (run (stripe.row w) i)) :
    ∃ n s, d≤n ∧ reader.Clear (start w) n (reader.state 0 (frame w d s)) ∧
      (∀ i : Nat,Scan.bit (s (d+i))=run (stripe.row w) d (1+↑i)) ∧
      (Scan.probe model (phase d) s (d+1)=true ↔
        alarm.fires (run (stripe.row w) (d+1))) := by
  obtain ⟨n,s,l,g,z⟩ := track w d (matchingSteps h)
  have a := quiet w d (matchingSteps h)
  rw [encoded]
  refine ⟨n,s,l,g,z.data,?_⟩
  rw [z.test,and_iff_right rfl,run,nextAlarm a]

theorem running (h : ¬alarm.eventually (stripe.row w)) (n : Nat) :
    ¬CTS.halted (iterateSource CTS.next (start w) n) := by
  obtain ⟨r,s,l,a,_⟩ := synchronized (d:=n) (w:=w) (fun i _ e => h ⟨i,e⟩)
  intro empty
  have after (j : Nat) : CTS.halted (iterateSource CTS.next (start w) (n+j)) := by
    induction j with
    | zero => exact empty
    | succ j ih =>
      have e (i : Nat) (c : CTS.Config reader.program) :
          iterateSource CTS.next c (i+1)=CTS.next (iterateSource CTS.next c i) := by
        induction i generalizing c with
        | zero => rfl
        | succ i ih => exact ih (CTS.next c)
      rw [←Nat.add_assoc,e]
      unfold CTS.halted at ih ⊢
      rw [CTS.next,ih]
      exact ih
  have z := after (r-n)
  rw [Nat.add_sub_of_le l] at z
  have u := a.arrive 0
  rw [Nat.add_zero] at u
  rw [u] at z
  change reader.encode (frame w n s)=[] at z
  simp [frame,Scan.board,Scan.first,Tag.Table.encode,Tag.Table.token] at z

theorem endless :
    ¬alarm.eventually (stripe.row []) ∧
    ¬Halts CTS.next target.marked (CTS.initial target.prog (tape [])) ∧
    (∀ n, ¬CTS.halted (iterateSource CTS.next (start []) n)) ∧
    (∀ j, let y := run (stripe.row []) (7*j+6)
          wants y=true ∧ blocks y=true) := by
  have a : ¬alarm.eventually (stripe.row []) := by rw [encoded,empty];exact silent
  exact ⟨a,fun u => a ((alarm_iff _).mpr u),running a,by rw [encoded,empty];exact active⟩

theorem arbitrarilyLate (m : Nat) :
    ∃ w : List Bool,
      Halts CTS.next target.marked (start w) ∧
      (∀ i≤m, ¬target.marked (iterateSource CTS.next (start w) i)) ∧
      (∀ t≤m, ¬alarm.fires (run (stripe.row w) t)) := by
  obtain ⟨w,_,a,b⟩ := late (m+1)
  obtain ⟨n,s,l,e,_⟩ := synchronized b
  exact ⟨w,(alarm_iff _).mp a,fun i hi => e.avoid (by omega),fun t ht => b t (by omega)⟩

end Rule30.Watched.Control.Seven.Edge
