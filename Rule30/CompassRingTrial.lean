import Rule30.CompassRingCheck

/-!
A Boolean launch test for a proposed strobe. Its arguments contain
neither a rank nor a proposed number of commands. It compares finite
windows from multiple times and is not a fixed-site detector.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open HeadPilot (q)
open Plan (Target)
open CTS (initial next Config)
open Pulse (Word)
open Queue (someUpTo anyBound)

def runAt (d : Bank) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | m+1, x, t => someUpTo t fun a =>
      eventAt d x a && runAt d m (q.after x a) (t-a)

def launched (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun m => runAt d m x t

def trial (d : Bank) (r : Int) (x : Row) (t : Nat) :=
  launched d x t && q.after x t r

theorem runCheck {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) (m t : Nat) :
    runAt (compile p) m x t=true ↔ Runs (compile p) x m t := by
  induction m generalizing c x t with
  | zero =>
    rw [runAt,decide_eq_true_eq]
    constructor
    · rintro rfl;exact .start
    intro g;cases g;rfl
  | succ m ih =>
    have u (a : Nat) : eventAt (compile p) x a=true ↔ Event (compile p) x a := by
      obtain ⟨_,_,rfl⟩ := h
      exact eventCheck ..
    simp only [runAt,anyBound,Bool.and_eq_true,u]
    constructor
    · rintro ⟨a,f,g,v⟩
      rw [ih (nextState n h g)] at v
      have := Runs.more g v
      rwa [Nat.add_sub_of_le f] at this
    intro r
    cases r with
    | @more _ a _ b g v =>
      refine ⟨a,by omega,g,?_⟩
      rw [Nat.add_sub_cancel_left,ih (nextState n h g)]
      exact v

theorem recognized {p : Target} (n : p.prog.size=3) (w : Word) (t : Nat) :
    launched (compile p) (code.row w) t=true ↔ ∃ m, Runs (compile p) (code.row w) m t := by
  simp only [launched,anyBound,runCheck n (init p w)]
  constructor
  · rintro ⟨m,_,r⟩
    exact ⟨m,r⟩
  rintro ⟨m,r⟩
  exact ⟨m,many r,r⟩

theorem correct (p : Target) (n : p.prog.size=3) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, trial (compile p) (line p.mark.val) (code.row w) t=true := by
  simp only [trial,Bool.and_eq_true,recognized n,marked p n w]
  constructor
  · rintro ⟨m,t,r,u⟩
    exact ⟨t,⟨m,r⟩,u⟩
  rintro ⟨t,⟨m,r⟩,u⟩
  exact ⟨m,t,r,u⟩

theorem pilotTrial (w : Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ t, trial (compile Plan.pilot) 119 (code.row w) t=true :=
  correct Plan.pilot rfl w

end Rule30.Rotor.Front.Pair.Compass.Ring
