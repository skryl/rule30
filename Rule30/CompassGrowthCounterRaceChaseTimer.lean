import Rule30.CompassGrowthCounterRaceChaseAdjust

/-!
One station transition and one step of each walker per
ordinary tick. No position is supplied to the station. Only
the scout's presence at the station affects its decision.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase

structure Watch (p : Nat) where
  pc : Label p
  save : Spare
  wait : Fin 290
  team : Pair
  deriving DecidableEq, Repr

variable {p : Nat}

def pending (pc : Label p) (e : Spare) (d : Nat) (a : Pair) : Watch p :=
  ⟨pc,e,⟨min d 289,by omega⟩,a⟩

def mark (pc : Label p) (e : Spare) (a : Pair) := pending pc e 0 a

def tick (c : Watch p) (b : Bits) : Watch p :=
  if c.wait.val=0 then
    let o := route p b (arrived c.team) c.save c.pc
    pending o.pc o.save (o.ticks-1) (next (applyAction o.act c.team))
  else pending c.pc c.save (c.wait.val-1) (next c.team)

def travel : Watch p → Row → Nat → Watch p
  | c, _, 0 => c
  | c, z, k+1 => travel (tick c (taps z)) (step z) k

def signal (c : Watch p) := c.wait.val=0 ∧ c.pc=.stop
def detects (c : Watch p) (z : Row) := ∃ k,signal (travel c z k)

variable {pc : Label p} {e : Spare} {d k : Nat} {a : Pair} {z : Row} {o : Order p}

theorem plus (c : Watch p) (z : Row) (k t : Nat) :
    travel c z (k+t)=travel (travel c z k) (run z k) t := by
  induction k generalizing c z with
  | zero => rw [Nat.zero_add,travel,run]
  | succ k ih =>
    rw [Nat.succ_add,travel,travel,ih]
    have l : run z (k+1)=run (step z) k := by rw [Nat.add_comm,run_add];rfl
    rw [l]

theorem one (a : Pair) (k : Nat) : runWalk a (k+1)=runWalk (next a) k := by
  rw [Nat.add_comm,add];rfl

theorem pause (pc : Label p) (e : Spare) (a : Pair) (z : Row) (h : d≤289) (l : k≤d) :
    travel (pending pc e d a) z k=pending pc e (d-k) (runWalk a k) := by
  induction k generalizing a d z with
  | zero => rfl
  | succ k ih =>
    rw [travel,tick,one,show d-(k+1)=d-1-k by omega]
    simp only [pending,Nat.min_eq_left h,if_neg (show d≠0 by omega)]
    exact ih (next a) (step z) (by omega) (by omega)

theorem depart (f : issue pc e a z=o) (l : 0<k) (u : k≤o.ticks) :
    travel (mark pc e a) z k=pending o.pc o.save (o.ticks-k) (runWalk (applyAction o.act a) k) := by
  have h : o.ticks≤286 := by
    rw [←f];exact (bounded ..).2
  cases k with
  | zero => omega
  | succ k =>
    rw [travel,tick,one,show o.ticks-(k+1)=o.ticks-1-k by omega]
    unfold issue at f
    change travel (pending _ _ _ _) (step z) k=_
    simp only [mark,pending,f]
    exact pause _ _ _ _ (by omega) (by omega)

theorem arrival (f : issue pc e a z=o) :
    travel (mark pc e a) z o.ticks=mark o.pc o.save (arriveTeam o a) := by
  have h : 0<o.ticks := by rw [←f];exact (bounded ..).1
  rw [depart f h (Nat.le_refl _),Nat.sub_self];rfl

theorem busy (f : issue pc e a z=o) (b : pc≠.stop) (u : k<o.ticks) :
    ¬signal (travel (mark pc e a) z k) := by
  by_cases h : k=0
  · rw [h,travel]
    exact fun v => b v.2
  rw [depart f (by omega) (by omega),signal,pending]
  dsimp only
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
