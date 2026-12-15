import Rule30.WatchHeadCanalParitySource

/-! The initial two-generation scan is independent of the marked
phase and parity. One stationary detector at all ticks is exact
on the displayed family. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
open Compass.Pulse (Word)

def marked (w : Word) := Halts CTS.next goal.marked (initial w)
def slot (n : Nat) (w : Word) := Scan.Rounds.slot prog n (tape w)
def reader (n : Nat) (w : Word) := Scan.Rounds.reader prog n (tape w)
def code (n : Nat) := Scan.Rounds.code prog n

theorem long (w : Word) :
    12*w.length+6≤Scan.count prog (tape w) ∧ 3*w.length+2≤writes w := by
  have h := many w
  rw [count,width]
  omega

theorem earlier (w : Word) {i : Nat} (e : i<Scan.count prog (tape w)) :
    ¬goal.marked (iterateSource CTS.next (initial (tape w)) i) :=
  (history w).2.1 i e

theorem now (w : Word) : goal.marked (Scan.outcome prog (tape w)) ↔ parity w=true := by
  rw [result]
  cases parity w
  · exact iff_of_false (fun m => (by decide : (2:Nat)≠0) (congrArg Fin.val m.1)) (by decide)
  exact ⟨fun _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem source (w : Word) : marked (tape w) ↔ parity w=true := by
  constructor
  · rintro ⟨i,e⟩
    have l : Scan.count prog (tape w)≤i := Nat.le_of_not_lt fun v => earlier w v e
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Scan.add] at e
    change goal.marked (iterateSource CTS.next (Scan.outcome prog (tape w)) k) at e
    cases k with
    | zero => exact (now w).mp e
    | succ k =>
      rw [iterateSource,result] at e
      by_cases h : parity w=true
      · exact h
      rw [Bool.eq_false_iff.mpr h] at e
      exact False.elim (Queue.silent (p:=goal) (show CTS.halted (CTS.next (stop false)) from rfl) k e)
  exact fun h => ⟨Scan.count prog (tape w),(now w).mpr h⟩

theorem symbol (w : Word) :
    (Scan.outcome prog (tape w)).tape=[parity w] := by
  rw [result]
  cases parity w <;> rfl

theorem enough (w : Word) : 2≤Scan.count prog (tape w) := by have := long w;omega

theorem exact (n : Nat) (w : Word) :
    Watched.alarm.eventually ((code n).row (tape w)) ↔ marked (tape w) := by
  rw [source,code,Scan.Rounds.exact _ _ (enough w),symbol]
  simp

theorem first (n : Nat) {w : Word} (h : parity w=true) :
    let s := slot n w
    Watched.Control.First ((code n).row (tape w)) (s.time+(55+129*distance s.time n)) := by
  apply Scan.Rounds.first _ _ (enough w)
  rw [symbol,h];rfl

theorem live (n : Nat) (w : Word) :
    Scan.Path prog (reader n w) 0 (Scan.count prog (tape w)) (Scan.ticks prog (tape w)) ∧
    (∀ i<Scan.count prog (tape w), ∃ r d, 0<d ∧ r+d≤Scan.ticks prog (tape w) ∧
      (reader n w).State (iterateSource CTS.next (initial (tape w)) i) r ∧
      Scan.command prog (reader n w) r d) ∧
    ((reader n w).Mark prog.size goal.mark.val ((reader n w).row (Scan.ticks prog (tape w))) ↔
      parity w=true) := by
  exact ⟨Scan.Rounds.real _ _ _,Scan.Rounds.earlier _ _ _,
    ((reader n w).mark (p:=goal) (Scan.Rounds.atEnd prog n (tape w))).symm.trans (now w)⟩

theorem diagnostic (n : Nat) (w : Word) (b : Bool) :
    let s := slot n w
    Watched.alarm.eventually (trial (run ((code n).row (tape w)) s.time) (s.base+31) b) ↔ b=true :=
  Scan.Rounds.diagnostic prog n (enough w) (symbol w) b

theorem outside (n : Nat) :
    marked [true,false,false,false] ∧
    ¬Watched.alarm.eventually ((code n).row [true,false,false,false]) := by
  refine ⟨⟨0,rfl,rfl⟩,?_⟩
  rw [code,Scan.Rounds.exact prog n (by decide +kernel)]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Parity
