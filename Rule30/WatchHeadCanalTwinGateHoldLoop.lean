import Rule30.WatchHeadCanalTwinGateHoldClock

/-! A pending request can be deferred for any number of laps.
Releasing it causes the first 01 and the first vertical 1001. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
open Meter.Thirteen
set_option Elab.async false

def Waiting (x : Row) (i : Nat) := Lower x 0 (11+i) ∧ ¬hit x 0

def Pending (y : Nat → Row) (k : Nat) :=
  Loaded (y (13*k)) ∧ ∀i<13*k,Waiting (y i) i

def Reports (y : Nat → Row) (k : Nat) :=
  FirstAt (fun t => hit (y t) 0) (13*k+13) ∧ Cycle.Miss y (13*k+21)

variable {x : Row} {f : Schedule} {t k j : Nat}

theorem Pending.step (s : Pending (path x f) k) (h : f k=true) :
    Pending (path x f) (k+1) := by
  have a : Loaded (active x f k) := s.1
  refine ⟨show Loaded (active x f (k+1)) by rw [next h];exact a.renew,?_⟩
  intro i l
  by_cases u : i<13*k
  · exact s.2 i u
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
  by_cases b : d=0
  · subst d
    refine ⟨a.1.phase (by omega),?_⟩
    have r := a.2 0 (by decide)
    exact fun j => Bool.false_ne_true (r.trans j.2)
  by_cases g : d≤6
  · rw [entered h x (by omega) g]
    rcases Nat.lt_or_eq_of_le g with m|m
    · obtain ⟨p,q⟩ := a.inlet.1.1 d m
      exact ⟨p.phase (by omega),q⟩
    subst d
    have e : midway (active x f k) 0=true := a.inlet.2.1.current
    exact ⟨a.inlet.1.2.phase (by omega),fun j => Bool.false_ne_true (j.1.symm.trans e)⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤d)
  rw [←Nat.add_assoc,reset h x (by omega) (by omega)]
  obtain ⟨p,q⟩ := a.inlet.2.returns.1.1 v (by omega)
  exact ⟨p.phase (by omega),q⟩

theorem Pending.repeat (s : Pending (path x f) k) (e : k≤j)
    (h : ∀u,k≤u → u<j → f u=true) : Pending (path x f) j := by
  induction j with
  | zero => rw [show 0=k by omega];exact s
  | succ u ih =>
    by_cases l : k=u+1
    · rwa [←l]
    exact (ih (by omega) (fun i a b => h i a (by omega))).step (h u (by omega) (by omega))

theorem Pending.report (s : Pending (path x f) k) (h : ∀i≥k,f i=false) :
    Reports (path x f) k := by
  have m : Loaded (active x f k) := s.1
  have quiet (i : Nat) (l : i<13*k+13) : Waiting (path x f i) i := by
    by_cases u : i<13*k
    · exact s.2 _ u
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    rw [resumed h]
    obtain ⟨p,q⟩ := m.out.1.1 j (by omega)
    exact ⟨p.phase (by omega),q⟩
  have a : Fire (path x f (13*k+13)) := by rw [resumed h];exact m.out.2
  refine ⟨⟨⟨a.1.current,a.2⟩,fun i l => (quiet i l).2⟩,?_⟩
  have e : Cycle.date k+5=13*k+13 := by unfold Cycle.date;omega
  have q : ∀i<Cycle.date k+5,path x f i (-3)=Meter.Thirteen.beat 3 i :=
    fun i l => (quiet i (by omega)).1 3
  have z : Fire (path x f (Cycle.date k+5)) := by rw [e];exact a
  have b : ∀i,path x f (Cycle.date k+5+i)=run (path x f (Cycle.date k+5)) i := by
    intro i
    rw [e,Nat.add_assoc,resumed h,resumed h,run_add]
  have r := (Cycle.fromZero q z b).2.2.2
  rwa [show Cycle.date k+13=13*k+21 by omega] at r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
