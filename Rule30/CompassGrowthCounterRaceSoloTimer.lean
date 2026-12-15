import Rule30.CompassGrowthCounterRaceSoloRefill

/-!
A one-tick implementation. The controller reads the same
four fixed sites and one presence bit. The only moving
probe is the sample at the head's current site.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
open Chase (Spare Order)

structure Watch (p : Nat) where
  pc : Label p
  save : Spare
  wait : Fin 290
  head : Head
  deriving DecidableEq, Repr

variable {p : Nat}

def pending (pc : Label p) (e : Spare) (d : Nat) (h : Head) : Watch p :=
  ⟨pc,e,⟨min d 289,by omega⟩,h⟩

def mark (pc : Label p) (e : Spare) (h : Head) := pending pc e 0 h

def tick (c : Watch p) (z : Row) : Watch p :=
  if c.wait.val=0 then
    let o := issue c.pc c.save c.head z
    pending o.pc o.save (o.ticks-1) (next (command o.act c.head) z)
  else pending c.pc c.save (c.wait.val-1) (next c.head z)

def travel : Watch p → Row → Nat → Watch p
  | c, _, 0 => c
  | c, z, k+1 => travel (tick c z) (step z) k

variable {pc : Label p} {e : Spare} {d k : Nat} {h : Head} {z : Row} {o : Order p}

theorem advanceTime (c : Watch p) (z : Row) (k t : Nat) :
    travel c z (k+t)=travel (travel c z k) (run z k) t := by
  induction k generalizing c z with
  | zero => rw [Nat.zero_add,travel,run]
  | succ k ih =>
    rw [Nat.succ_add,travel,travel,ih]
    have l : run z (k+1)=run (step z) k := by rw [Nat.add_comm,run_add];rfl
    rw [l]

theorem one (h : Head) (z : Row) (k : Nat) :
    roam h z (k+1)=roam (next h z) (step z) k := by
  rw [Nat.add_comm,plus];rfl

theorem pause (pc : Label p) (e : Spare) (h : Head) (z : Row) (l : d≤289) (u : k≤d) :
    travel (pending pc e d h) z k=pending pc e (d-k) (roam h z k) := by
  induction k generalizing h d z with
  | zero => rfl
  | succ k ih =>
    rw [travel,tick,one,show d-(k+1)=d-1-k by omega]
    simp only [pending,Nat.min_eq_left l,if_neg (show d≠0 by omega)]
    exact ih (next h z) (step z) (by omega) (by omega)

theorem depart (f : issue pc e h z=o) (l : 0<k) (u : k≤o.ticks) :
    travel (mark pc e h) z k=pending o.pc o.save (o.ticks-k)
      (roam (command o.act h) z k) := by
  have v : o.ticks≤286 := by rw [←f];exact (Chase.bounded ..).2
  cases k with
  | zero => omega
  | succ k =>
    rw [travel,tick,one,show o.ticks-(k+1)=o.ticks-1-k by omega]
    change travel (pending _ _ _ _) (step z) k=_
    simp only [mark,pending,f]
    exact pause _ _ _ _ (by omega) (by omega)

theorem arrival (f : issue pc e h z=o) :
    travel (mark pc e h) z o.ticks=mark o.pc o.save (arrive o h z) := by
  have b : 0<o.ticks := by rw [←f];exact (Chase.bounded ..).1
  rw [depart f b (Nat.le_refl _),Nat.sub_self];rfl

def Equal (u : Watch p) (v : Chase.Watch p) :=
  u.pc=v.pc ∧ u.save=v.save ∧ u.wait=v.wait

theorem Link.equal {a : Chase.Pair} (f : Link p pc e h a z) (k : Nat) :
    Equal (travel (mark pc e h) z k) (Chase.travel (Chase.mark pc e a) z k) := by
  induction k using Nat.strongRecOn generalizing pc e h a z with
  | ind k ih =>
    let o := Chase.issue pc e a z
    have l : 0<o.ticks := (Chase.bounded ..).1
    have g : issue pc e h z=o := f.sameOrder
    have j : Chase.issue pc e a z=o := rfl
    by_cases b : k=0
    · subst k;exact ⟨rfl,rfl,rfl⟩
    by_cases u : k≤o.ticks
    · rw [depart g (by omega) u,Chase.depart j (by omega) u]
      exact ⟨rfl,rfl,rfl⟩
    rw [show k=o.ticks+(k-o.ticks) by omega,advanceTime,Chase.plus,
      arrival g,Chase.arrival j]
    exact ih _ (by omega) f.advance

def initial (p : Nat) : Watch p := pending (.check (idx p 0)) 0 289 dock

theorem equal (p x y t : Nat) :
    Equal (travel (initial p) (board p x (plan y)) t)
      (Chase.travel (Chase.initial p) (board p x (plan y)) t) := by
  rw [initial,Chase.initial]
  by_cases l : t≤289
  · rw [pause _ _ _ _ (by decide) l,Chase.pause _ _ _ _ (by decide) l]
    exact ⟨rfl,rfl,rfl⟩
  rw [show t=289+(t-289) by omega,advanceTime,Chase.plus,
    pause _ _ _ _ (by decide) (Nat.le_refl _),Chase.pause _ _ _ _ (by decide) (Nat.le_refl _),
    idle,Chase.quiet]
  exact (Link.check x y 0 (Nat.zero_le p) (Nat.zero_le x)).equal _

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
