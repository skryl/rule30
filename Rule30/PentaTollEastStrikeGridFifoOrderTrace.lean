import Rule30.PentaTollEastStrikeGridFifoOrderDates

/-! Exact synchronization, including skipped instructions, a possible
empty initial row, a terminal boundary, and the whole unbounded regime. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
set_option Elab.async false
set_option maxHeartbeats 1750000
set_option maxRecDepth 720

abbrev Config := CTS.Config program
def Reach (c : Config) (n : Nat) :=
  ∀j,j<n → ¬CTS.halted (iterateSource CTS.next c j)
def Trace (d : Nat) (q : Bool) (r : Script) (x : Row) (c : Config) :=
  ∀n,Reach c n → Still x (date d q r n) ∧
    Journey (iterateSource CTS.next c n) (run x (date d q r n))

variable {q p e b : Bool} {r s : Script} {w v u : Word}
  {x y : Row} {d n k : Nat} {c : Config}

theorem Reach.shift (h : Reach c (n+1)) : Reach (CTS.next c) n :=
  fun j l => h (j+1) (by omega)

theorem beginTrace (h : Trace d q [] x c) : Journey c x :=
  (h 0 (fun _ l => False.elim (by omega))).2

theorem repeatPulse (n k : Nat) (x : Row) (a : ¬Plate.alarm.eventually x) :
    (Pulse x true → Journey (iterateSource CTS.next (even n) k) (run x (7*k))) ∧
    (Pulse x false → Journey (iterateSource CTS.next (odd n) k) (run x (7*k))) := by
  induction k generalizing n x with
  | zero => exact ⟨fun p => .even n p a,fun p => .odd n p a⟩
  | succ k ih =>
    rw [iterateSource,evenNext,iterateSource,oddNext,
      show 7*(k+1)=7+7*k by omega,run_add]
    exact ⟨fun p => (ih n _ (silentForever a _).1).2 p.shift,
      fun p => (ih (n+1) _ (silentForever a _).1).1 p.shift⟩

theorem never (v : verdict w=true) (k : Nat) :
    Journey (iterateSource CTS.next (config (finalPhase w) (finalTape w)) (k+1))
      (run ((job (compile w)).slot (compile w).length) (524288*slack w+7*(k+1))) := by
  let r := compile w
  have f : finishFlag false r=true := (compiled w).2.trans v
  have z : run ((job r).slot r.length) (524288*slack w+7*(k+1))=
      run (run (run (job r).row (job r).date) 7) (7*k) := by
    have := (bound r).1
    have h : slack w=(job r).size-r.length := rfl
    rw [Spool.Job.slot,←run_add,←run_add,←run_add,Spool.Job.date,h,
      show 524288*r.length+(524288*((job r).size-r.length)+7*(k+1))=
        524288*(job r).size+(7+7*k) by omega]
  have a : ¬Plate.alarm.eventually (run (run (job r).row (job r).date) 7) := by
    rw [←run_add]
    have s := noReport f
    have h : ∀t,¬Plate.alarm.fires (run (job r).row t) := by
      intro t
      rw [exactTimes,f]
      simp
    rintro ⟨t,b⟩
    rw [←run_add] at b
    exact h _ b
  obtain ⟨h,j,l,b⟩ := active w v
  obtain ⟨m,g⟩ := Nat.exists_eq_add_of_le (show 1≤2*j by omega)
  rw [h,b,twiceWord,g,Nat.add_comm 1,z]
  change Journey (iterateSource CTS.next (even m) (k+1)) _
  rw [iterateSource,evenNext]
  exact (repeatPulse _ _ _ a).2 (alternate (valid r).done)

theorem lastTrace (w : Word) :
    Trace (slack w) (finishFlag false (compile w)) []
      ((job (compile w)).slot (compile w).length) (config (finalPhase w) (finalTape w)) := by
  intro n l
  cases n with
  | zero => exact ⟨fun _ h => False.elim (by rw [date,if_pos rfl] at h;omega),arrived w⟩
  | succ k =>
    cases e : verdict w
    · have z := l 0 (by omega)
      rw [(dead w).mp e] at z
      exact False.elim (z rfl)
    rw [date,if_neg (by omega)]
    exact ⟨(silentForever (noReport ((compiled w).2.trans e)) _).2,never e k⟩

theorem lift (h : Printed q r x y) (g : Walk p u (symbols q r) e v)
    (z : Trace d (finishFlag q r) [] y (config e v)) : Trace d q r x (config p u) := by
  induction h generalizing p u with
  | done =>
    rw [symbols] at g
    cases g
    exact z
  | @more q a r x y t i f h ih =>
    intro n l
    by_cases a0 : a.face.valid q=true
    · cases n with
      | zero =>
        rw [date,if_pos a0,if_pos rfl]
        exact ⟨fun _ b => False.elim (by omega),
          (Printed.more t i f h).fromStart a0 g (beginTrace z)⟩
      | succ n =>
        rw [symbols,if_pos a0] at g
        cases g with
        | take g =>
          have b := l.shift
          rw [one] at b
          obtain ⟨u,v⟩ := ih g z n b
          rw [advance a0,iterateSource,one,run_add]
          exact ⟨f.add u,v⟩
    rw [symbols,if_neg a0] at g
    obtain ⟨u,v⟩ := ih g z n l
    rw [idle a0,run_add]
    exact ⟨f.add u,v⟩

theorem trace (w : Word) :
    Trace (slack w) false (compile w) (encoding.row w) (CTS.initial program w) := by
  rw [built]
  have z := pathToEnd w
  rw [←(compiled w).1] at z
  exact lift (printed _) z (lastTrace _)

theorem aligned (h : Reach (CTS.initial program w) n) :
    Still (encoding.row w) (time w n) ∧
      Journey (iterateSource CTS.next (CTS.initial program w) n)
        (run (encoding.row w) (time w n)) := trace w n h

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Order.Record
