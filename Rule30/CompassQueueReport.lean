import Rule30.CompassQueueState

/-!
This is a restarted observer on moving frames, not Rule30.Detector.
Its report time includes the final pair of first-clearance waits.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue
open CTS (Program Config next halted)
open Ruler (frame)

inductive Report (size d : Nat) : Row → Nat → Nat → Prop
  | finish {x t} : Event size d x true t → Report size d x 0 (ticks d x t)
  | advance {x t m u} : Event size d x false t →
      Report size d (frame x (ticks d x t)) m u →
      Report size d x (m+1) (ticks d x t+u)

theorem sound {p : Program} {c : Config p} {x : Row} {m t : Nat}
    (h : State c x) (r : Report p.size (data p).length x m t) :
    halted (iterateSource next c m) ∧ m<t := by
  induction r generalizing c with
  | finish f =>
    obtain ⟨_,_,u,k,g,_⟩ := command h
    obtain ⟨rfl,rfl⟩ := (k ..).mp f
    have a := fixedClock h
    rw [ticks,a.1]
    exact ⟨g.mp rfl,Nat.mul_pos a.2 u⟩
  | advance f _ ih =>
    obtain ⟨_,_,u,k,_,g⟩ := command h
    obtain ⟨rfl,rfl⟩ := (k ..).mp f
    have a := fixedClock h
    obtain ⟨v,z⟩ := ih (g rfl)
    rw [ticks,a.1]
    exact ⟨v,by have := Nat.mul_pos a.2 u;omega⟩

theorem complete {p : Program} {c : Config p} {x : Row} (h : State c x)
    (r : Halts next halted c) :
    ∃ m t, Report p.size (data p).length x m t := by
  obtain ⟨n,e⟩ := r
  induction n generalizing c x with
  | zero =>
    obtain ⟨_,_,_,k,g,_⟩ := command h
    exact ⟨_,_,.finish ((k ..).mpr ⟨(g.mpr e).symm,rfl⟩)⟩
  | succ n ih =>
    obtain ⟨b,t,_,k,g,v⟩ := command h
    cases b
    · obtain ⟨_,_,a⟩ := ih (v rfl) e
      exact ⟨_,_,.advance ((k ..).mpr ⟨rfl,rfl⟩) a⟩
    exact ⟨_,_,.finish ((k ..).mpr ⟨rfl,rfl⟩)⟩

theorem unique {p : Program} {c : Config p} {x : Row} {m n t u : Nat}
    (h : State c x) (a : Report p.size (data p).length x m t)
    (b : Report p.size (data p).length x n u) : m=n ∧ t=u := by
  induction a generalizing c n u with
  | finish f =>
    obtain ⟨_,_,_,k,_,_⟩ := command h
    obtain ⟨rfl,rfl⟩ := (k ..).mp f
    cases b with
    | finish d => rw [((k ..).mp d).2];exact ⟨rfl,rfl⟩
    | advance d _ => have := ((k ..).mp d).1;contradiction
  | advance f _ ih =>
    obtain ⟨_,_,_,k,_,v⟩ := command h
    obtain ⟨rfl,rfl⟩ := (k ..).mp f
    cases b with
    | finish d => have := ((k ..).mp d).1;contradiction
    | advance d z =>
      obtain ⟨_,rfl⟩ := (k ..).mp d
      obtain ⟨rfl,rfl⟩ := ih (v rfl) z
      exact ⟨rfl,rfl⟩

theorem correct {p : Program} {c : Config p} {x : Row} (h : State c x) :
    Halts next halted c ↔ ∃ m t, Report p.size (data p).length x m t := by
  refine ⟨complete h,?_⟩
  rintro ⟨m,t,a⟩
  exact ⟨m,(sound h a).1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue
