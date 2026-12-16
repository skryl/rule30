import Rule30.CanalBallotThreeFinish

/-! Three consecutive queue tapes are read from generated sites near
a fixed receiver. All eight combinations of edits compose correctly. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
open Meter.Thirteen
open Poll (post)
set_option Elab.async false

def time (n k : Nat) :=
  if k=8 then start n else if k=9 then start n+62 else if k=10 then start n+82
  else Gate.Tag.time n k

def read (n : Nat) (y : Nat → Row) (k : Nat) :=
  if k=8 then Gate.Tag.eighth (y (time n k)) 0
  else if k=9 then nine (y (time n k))
  else if k=10 then ten (y (time n k))
  else Gate.Tag.read n y k

def select (a b u v w : Bool) (k : Nat) : Two.Data :=
  if k<8 then (!a,b) else if k=8 then Gate.Tag.choice a b u
  else if k=9 then Gate.Tag.choice a b (u ^^ v)
  else Gate.Tag.choice a b ((u ^^ v) ^^ w)

variable {n : Nat}

theorem increasing (n k : Nat) : time n k<time n (k+1) := by
  by_cases q : k=7 ∨ k=8 ∨ k=9 ∨ k=10
  · rcases q with h|h|h|h <;> rw [h]
    · change 7<start n;unfold start;omega
    · change start n<start n+62;omega
    · change start n+62<start n+82;omega
    change start n+82<Gate.Tag.offset n+21
    unfold start Train.lead Gate.Tag.offset
    omega
  rw [time,if_neg (by omega),if_neg (by omega),if_neg (by omega),
      time,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  exact Gate.Tag.increasing n k

theorem display (l : 0<n) (a b u v w : Bool) (k : Nat)
    (h : Cycle.Covers (Gate.Tag.choice a b ((u ^^ v) ^^ w)) k) :
    read n (movie n a b u v w) k=(Cycle.current (select a b u v w k) k).tape := by
  have g := supplied l a b
  by_cases z : k=8
  · rw [z]
    change Gate.Tag.eighth (movie n a b u v w (start n+0)) 0=_
    rw [inside]
    change Gate.Tag.eighth (one (inlet n a b) u) 0=_
    rw [(g.firstRead u).2]
    change _=(Cycle.current (Gate.Tag.choice a b u) 8).tape
    cases a <;> cases b <;> cases u <;> rfl
  by_cases r : k=9
  · rw [r]
    change nine (movie n a b u v w (start n+62))=_
    rw [inside]
    change nine (Gate.switch (run (one (inlet n a b) u) 62) 26 v)=_
    rw [((g.secondAt u).2.secondRead v).2]
    change _=(Cycle.current (Gate.Tag.choice a b (u ^^ v)) 9).tape
    cases a <;> cases b <;> cases u <;> cases v <;> rfl
  by_cases j : k=10
  · rw [j]
    change ten (movie n a b u v w (start n+82))=_
    rw [inside]
    change ten (Gate.switch (run (two (inlet n a b) u v) 20) 19 w)=_
    rw [((g.thirdAt u v).2.thirdRead w).2]
    cases a <;> cases b <;> cases u <;> cases v <;> cases w <;> rfl
  rw [read,if_neg z,if_neg r,if_neg j,select]
  split
  · rename_i q
    have f := Gate.Tag.prefixRead (Gate.ready (post n) a b) false false q
    rw [Gate.genuine,Gate.Tag.read,Gate.Tag.time,if_pos q] at f
    rw [Gate.Tag.read,Gate.Tag.time,if_pos q,movie,if_pos (by unfold start;omega)]
    exact f
  exact suffix l (by omega) h

theorem simulation (l : 0<n) (a b : Bool) :
    let y := run (Train.source n a b)
    (∀k,Cycle.Covers (!a,b) k → read n y k=(Cycle.current (!a,b) k).tape) ∧
    ((∃t,Cycle.alarm y t) ↔ Cycle.halt (!a,b)) ∧
    (Cycle.halt (!a,b) → Cycle.Miss y (229+1677*n)) := by
  have g := outcome l a b false false false
  rw [ordinary,←grouping,←Gate.Tag.positive,←Cycle.outcome] at g
  refine ⟨fun k h => ?_,g⟩
  have f := display l a b false false false k h
  rw [ordinary,show select a b false false false k=(!a,b)
    by simp [select,Gate.Tag.choice]] at f
  exact f

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Three
