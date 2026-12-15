import Rule30.WatchHeadCanalParityAlarm

/-! The measured bit is written by the last actual Queue command.
The previous source steps include unboundedly many appends. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
open Compass.Pulse (Word)
open Scan (Path)

private theorem lastMove {p : CTS.Program} {c : Fast.Clock} (g : c.Enabled p)
    {s : CTS.Config p} {u k t : Nat} (v : c.State s u) (q : Path p c u (k+1) t) :
    ∃ r d, 0<d ∧ r+d=t ∧ c.State (iterateSource CTS.next s k) r ∧ Scan.command p c r d := by
  induction k generalizing s u with
  | zero =>
    cases q with
    | step a tail =>
      cases tail
      exact ⟨_,_,((c.transition g v).2 _ a).1,rfl,v,a⟩
  | succ k ih =>
    cases q with
    | step a tail => exact ih (((c.transition g v).2 _ a).2) tail

theorem finalMove (n : Nat) (w : Word) :
    let c := reader n w
    ∃ r d, 0<d ∧ r+d=Scan.ticks prog (tape w) ∧ c.State (last w) r ∧ Scan.command prog c r d := by
  have h := (live n w).1
  rw [count,←Nat.add_assoc] at h
  have q := lastMove (Scan.Rounds.table prog n (tape w)) ((reader n w).start rfl) h
  have e : iterateSource CTS.next (CTS.initial prog (tape w)) ((tape w).length+zeros w)=
      last w := (atLast w).1
  rw [e] at q
  exact q

theorem writesBit (w : Word) :
    (last w).tape=[true] ∧ prog.rules (last w).phase=[parity w] ∧
    (CTS.next (last w)).tape=[parity w] := by
  have q := (many w).2.2
  cases h : parity w <;> rw [h] at q <;> simp at q
  · rw [last,show config (zeros w) [true]=config 1 [true] by simp [config,q]]
    exact ⟨rfl,rfl,rfl⟩
  rw [last,show config (zeros w) [true]=config 3 [true] by simp [config,q]]
  exact ⟨rfl,rfl,rfl⟩

theorem tap (n : Nat) (w : Word) :
    let s := slot n w
    let c := reader n w
    c.tap (s.j+1)=s.pin ∧ c.row s.u s.pin=parity w ∧
    run ((code n).row (tape w)) s.time (s.base+31)=parity w :=
  Scan.Rounds.written prog n (symbol w)

theorem contrast (n : Nat) {w : Word} (h : parity w=true) :
    let s := slot n w
    let c := reader n w
    ∃ u, c.E+u=launch s.j [false] ∧ Rightmost (c.row s.u) (c.row u) s.pin :=
  Scan.Rounds.contrast prog n (w:=tape w) (v:=[]) (by rw [symbol,h])

theorem decision (n : Nat) (w : Word) :
    let s := slot n w
    let k := Scan.count prog (tape w)
    12*w.length+6≤k ∧ 3*w.length+2≤tally (initial (tape w)) (k-1) ∧
    (∀ i<k, ¬goal.marked (iterateSource CTS.next (initial (tape w)) i)) ∧
    (goal.marked (iterateSource CTS.next (initial (tape w)) k) ↔ parity w=true) ∧
    (Watched.alarm.eventually ((code n).row (tape w)) ↔ marked (tape w)) ∧
    (∀ b, Watched.alarm.eventually (trial (run ((code n).row (tape w)) s.time)
      (s.base+31) b) ↔ b=true) := by
  refine ⟨(long w).1,?_,fun _ e => earlier w e,now w,exact n w,diagnostic n w⟩
  rw [count,show (tape w).length+(zeros w+1)-1=(tape w).length+zeros w by omega,
    (atLast w).2.2]
  exact (long w).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
