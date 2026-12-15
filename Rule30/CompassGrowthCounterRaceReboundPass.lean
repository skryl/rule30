import Rule30.CompassGrowthCounterRaceReboundHistory

/-!
The first outgoing unit takes 268 ticks. Each subsequent
unit takes 286, including INC X whenever it is enabled.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound

structure Pass (r : Record) (t m : Nat) : Prop where
  seen : Seen r (t+25) (beginY m) 0
  wave : Front m 25 (r.rowAt (t+25))

structure DebitAt (r : Record) (t m i : Nat) : Prop where
  active : 0<i
  paid : i≤m
  seen : Seen r (t+scan i) (debit m i) (out i)
  wave : Front m (scan i) (r.rowAt (t+scan i))

variable {r : Record} {m t i : Nat}

theorem initial (m : Nat) : Pass (input 0 m) 0 m := by
  constructor
  · apply (opened 0 m).step (fun h => by cases h) (goY _) (k:=25)
    rw [startRow,run]
    exact enterY _
  rw [startRow,empty]
  exact (openWave m).after 25

theorem Pass.stop (v : Pass r t 0) : Seen r (t+26) (halt 0) 0 :=
  v.seen.step (fun h => by cases h) stopY (ending v.wave)

theorem Pass.first (v : Pass r t m) (b : 0<m) : DebitAt r t m 1 := by
  have e : t+scan 1=t+25+268 := by unfold scan;omega
  refine ⟨by decide,b,?_,?_⟩
  · rw [e]
    exact v.seen.step (fun h => by cases h) (firstY b) (outbound v.wave b)
  rw [e,Record.later v.seen.started]
  exact v.wave.after 268

theorem DebitAt.grant (v : DebitAt r t m i) (b : i<m) (g : digit i=2) :
    Seen r (t+scan i+1) (credit m i) (out i+1) :=
  v.seen.step (fun h => by cases h) (give b g) (Rebound.grant v.wave b g)

theorem DebitAt.next (v : DebitAt r t m i) (b : i<m) : DebitAt r t m (i+1) := by
  have e : t+scan (i+1)=t+scan i+286 := by rw [←scanStep,Nat.add_assoc]
  refine ⟨by omega,b,?_,?_⟩
  · rw [e]
    by_cases g : digit i=2
    · rw [show t+scan i+286=t+scan i+1+285 by omega]
      refine (v.grant b g).step (fun h => by cases h) (earned m g) ?_
      rw [Record.later v.seen.started]
      exact granted v.wave b g
    exact v.seen.step (fun h => by cases h) (skip b g) (through v.wave b g)
  rw [e,Record.later v.seen.started]
  exact v.wave.carry (scanStep _)

theorem Pass.scans (v : Pass r t m) (h : 0<i) (l : i≤m) : DebitAt r t m i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases b : i=0
    · subst i;exact v.first l
    exact (ih (by omega) (by omega)).next l

theorem DebitAt.correction (v : DebitAt r t m m) :
    Seen r (t+home m 0) (back m 0) (west m 0) ∧
    Front m (home m 0) (r.rowAt (t+home m 0)) := by
  have e : t+home m 0=t+scan m+(ticket (digit m)).lag := by rw [←scanHome,Nat.add_assoc]
  constructor
  · rw [e]
    exact v.seen.step (fun h => by cases h) (turn _) (away v.wave)
  rw [e,Record.later v.seen.started]
  exact v.wave.carry (scanHome _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Rebound
