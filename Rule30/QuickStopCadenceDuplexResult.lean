import Rule30.QuickStopCadenceDuplexLimit

/-! The first singleton change in either direction gives the complete opposite moving computation and reverses the stationary verdict. On subsequent laps the moving switch still works and reception fails. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

theorem reciprocal (b : Bool) :
    (∃ t,Tandem.alarm (history b) t) ↔
      Halts CTS.next CTS.halted (singleton (!b)) := by
  cases b
  · refine iff_of_false ?_ ?_
    · rintro ⟨t,e⟩;exact omitted t e
    rintro ⟨n,e⟩
    exact productive n e
  exact iff_of_true ⟨483,(emitted 483).mpr rfl⟩ ⟨1,drains.2⟩

theorem reception (n t : Nat) :
    Tandem.alarm (watch n) t ↔ n=0 ∧ t=483 := by
  cases n with
  | zero => exact (emitted t).trans (by simp)
  | succ n => exact iff_of_false (noLateAlarm (by omega) _) (by omega)

theorem exhaustion (n : Nat) :
    let y := swap n
    let s := site n
    tape (read y s)=[false] ∧ date y s 1=33 ∧
    tape (contact y s 33)=[] ∧ append (read y s)=[] := by
  obtain ⟨r,l,h⟩ := switched n
  have u := r.recover (n:=1) (by
    intro j e;rw [show j=0 by omega];exact fun t => List.cons_ne_nil _ _ t)
  rw [l] at u
  have out {p : Pins} {c : Cfg} (e : decode p=c) (v : CTS.halted c) : tape p=[] := by
    subst c;exact v
  have w := out u h
  dsimp only
  rw [read_top (altered n)]
  exact ⟨by decide,l,w,by decide⟩

theorem twoWay (b : Bool) :
    let y := edited b
    let s := rail b
    let z := sampleAt (!b)
    let r := rail (!b)
    (∀t, contact y s t=contact z r t) ∧
    (∀n,date y s n=date z r n) ∧
    decode (read y s)=singleton (!b) := by
  have m (t : Nat) : contact (edited b) (rail b) t=
      contact (sampleAt (!b)) (rail (!b)) t := by
    rw [contact,contact,read_top (shifted (changed b) t),read_top (shifted (atHead (!b)) t)]
  refine ⟨m,?_,(continued b).readout⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp only [date,ih,m]

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
