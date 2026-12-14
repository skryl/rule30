import Rule30.CompassQueueCheck

/-!
Trial is a bounded Boolean calculation for a proposed total elapsed
time in ordinary Rule 30 ticks. It gets two fixed header dimensions,
the initial row and the trial time. It gets no tape, source step count,
list of returns, end address, appendant table or halting bound.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open CTS (Program Config initial halted next)
open Ruler (frame)

def budget (d a : Nat) := Tally.period d*2^4*a

def reportAt (size d : Nat) : Nat → Row → Nat → Bool
  | 0, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a=t) && eventAt size d x true a
  | m+1, x, t => someUpTo t fun a =>
      decide (0<a ∧ budget d a≤t) && eventAt size d x false a &&
        reportAt size d m (frame x (budget d a)) (t-budget d a)

def trial (size d : Nat) (x : Row) (t : Nat) : Bool :=
  someUpTo t fun m => reportAt size d m x t

theorem guarded {p : Program} {c : Config p} {x : Row} {a : Nat}
    (h : State c x) (f : Event p.size (data p).length x false a) :
    0<a ∧ State (next c) (frame x (ticks (data p).length x a)) := by
  obtain ⟨_,_,u,g,_,v⟩ := command h
  obtain ⟨rfl,rfl⟩ := (g ..).mp f
  exact ⟨u,v rfl⟩

theorem reportCheck {p : Program} {c : Config p} {x : Row} (h : State c x) (m t : Nat) :
    reportAt p.size (data p).length m x t=true ↔ Report p.size (data p).length x m t := by
  induction m generalizing x c t with
  | zero =>
    simp only [reportAt,anyBound,Bool.and_eq_true,decide_eq_true_eq,checked h,
      budget,←clockTicks _ x]
    constructor
    · rintro ⟨a,_,⟨_,rfl⟩,f⟩
      exact .finish f
    intro e
    cases e with
    | @finish _ a f =>
      obtain ⟨_,_,u,g,_,_⟩ := command h
      obtain ⟨_,rfl⟩ := (g ..).mp f
      exact ⟨_,minimum ..,⟨u,rfl⟩,f⟩
  | succ m ih =>
    simp only [reportAt,anyBound,Bool.and_eq_true,decide_eq_true_eq,checked h,
      budget,←clockTicks _ x]
    constructor
    · rintro ⟨a,_,⟨⟨_,u⟩,f⟩,g⟩
      have z := (guarded h f).2
      have e := Report.advance f ((ih z _).mp g)
      rwa [Nat.add_sub_of_le u] at e
    intro e
    cases e with
    | @advance _ a _ u f g =>
      obtain ⟨v,z⟩ := guarded h f
      have := minimum (data p).length x a
      refine ⟨a,by omega,⟨⟨v,by omega⟩,f⟩,?_⟩
      rw [Nat.add_sub_cancel_left]
      exact (ih z _).mpr g

theorem trialCheck {p : Program} {c : Config p} {x : Row} (h : State c x) (t : Nat) :
    trial p.size (data p).length x t=true ↔ ∃ m, Report p.size (data p).length x m t := by
  simp only [trial,anyBound,reportCheck h]
  constructor
  · rintro ⟨m,_,a⟩
    exact ⟨m,a⟩
  rintro ⟨m,a⟩
  exact ⟨m,Nat.le_of_lt (sound h a).2,a⟩

theorem exactTrial (p : Program) (w : Pulse.Word) :
    Halts next halted (initial p w) ↔
      ∃ t, trial p.size (data p).length ((code p).row w) t=true := by
  simp only [observer,trialCheck (ready p w)]
  exact exists_comm

theorem uniqueTrial (p : Program) (w : Pulse.Word) {t u : Nat}
    (a : trial p.size (data p).length ((code p).row w) t=true)
    (b : trial p.size (data p).length ((code p).row w) u=true) : t=u := by
  obtain ⟨_,f⟩ := (trialCheck (ready p w) _).mp a
  obtain ⟨_,g⟩ := (trialCheck (ready p w) _).mp b
  exact (unique (ready p w) f g).2

end Rule30.Rotor.Front.Pair.Compass.Queue
