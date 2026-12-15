import Rule30.TwoSixValveScoutBoot

/-!
One trajectory, no supplied ray map, no timer for the exponential
returns. The observer still has a growing number of external gates.
-/
namespace Rule30.Two.Six.Valve.Scout
open Ray (Table)
open Ray.Field (Board Calibrated)

variable {m : Nat}

inductive Reach (s : Board) (p : Table m) (c : Ray.State m) : Nat → Pipe.Unit m → Prop where
  | initial {u : Pipe.Unit m} : Prime s p c u → Reach s p c 0 u
  | more {n : Nat} {u v : Pipe.Unit m} :
      Reach s p c n u → Dispatch s p u v → Reach s p c (n+1) v

variable {s : Board} {p : Table m} {c : Ray.State m} {n : Nat} {u v : Pipe.Unit m}

theorem Reach.unique (h : Calibrated s) (a : Reach s p c n u) (b : Reach s p c n v) :
    u=v := by
  induction a generalizing v with
  | initial e => cases b with | initial t => exact e.unique t
  | more _ e ih =>
    cases b with
    | more t g =>
      rw [←ih t] at g
      exact Dispatch.unique h e g

theorem Reach.correct (h : Calibrated s) (r : Head s) (a : Reach s p c n u) :
    Encodes s u (Pipe.active p c n) := by
  induction a with
  | initial e => exact Prime.initial h e
  | more _ e ih =>
    obtain ⟨v,x,y,_⟩ := ih.step r p
    rw [Dispatch.unique h e x,Pipe.active,Log.next_step]
    exact y

theorem runs (h : Calibrated s) (r : Head s) (p : Table m) (c : Ray.State m) (n : Nat) :
    ∃ u, Reach s p c n u := by
  induction n with
  | zero =>
    obtain ⟨u,e⟩ := launch h p c
    exact ⟨_,.initial e⟩
  | succ _ ih =>
    obtain ⟨u,x⟩ := ih
    obtain ⟨v,e,_⟩ := (Reach.correct h r x).step r p
    exact ⟨v,.more x e⟩

theorem Reach.report (h : Calibrated s) (r : Head s) (a : Reach s p c (n+1) u) :
    Output s u true ↔ Two.stopped p (iterateSource (Two.step p) c (n+1)) := by
  cases a with
  | more x e =>
    obtain ⟨v,g,_,y⟩ := (Reach.correct h r x).step r p
    rw [Dispatch.unique h e g]
    rw [Pipe.active,←Log.next_step (Finite.step p),(Finite.record p c (n+1)).1] at y
    rw [Two.stopped,←Grid.bit_iff]
    exact ⟨fun t => y.unique t,fun l => by rw [l] at y;exact y⟩

theorem equivalent (h : Calibrated s) (r : Head s) (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔ ∃ n u, Reach s p c (n+1) u ∧ Output s u true := by
  constructor
  · rintro ⟨n,e⟩
    obtain ⟨u,f⟩ := runs h r p c (n+1)
    have z := Two.fixed e 1
    rw [iterateSource,iterateSource] at z
    exact ⟨n,u,f,(Reach.report h r f).mpr (by rw [Log.next_step,z];exact e)⟩
  rintro ⟨n,u,f,g⟩
  exact ⟨n+1,(Reach.report h r f).mp g⟩

theorem installed (p : Table m) (c : Ray.State m) :
    Halts (Two.step p) (Two.stopped p) c ↔
      ∃ n u, Reach (Pipe.source p c) p c (n+1) u ∧ Output (Pipe.source p c) u true := by
  have e := Valve.reusable (Log.input p c) 0
  rw [Log.after_zero] at e
  exact equivalent (Valve.calibrated _) e p c

end Rule30.Two.Six.Valve.Scout
