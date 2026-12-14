import Rule30.CompassBeamCheck

/-!
Every three-entry command interval is recovered by the new edge
test. The source program and all marked launches are preserved.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Beam
open HeadPilot (q)
open Pulse (Word)
open Plan (Target)
open CTS (Config initial next)
open Ring (row code line popAt)
open Shuttle (Bank compile choose)
open Queue (someUpTo anyBound)

def eventAt (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun j => someUpTo t fun a => popAt x j a &&
    writeAt (j+1) (q.after x a) (choose d x) (t-a)

theorem eventCheck (j : Nat) (w : Word) (r : Nat → Word) (t : Nat) :
    eventAt (Shuttle.bank r) (row j w) t=true ↔ Ring.Event (Ring.bank r) (row j w) t := by
  simp only [eventAt,anyBound,Bool.and_eq_true,Ring.popCheck]
  constructor
  · rintro ⟨i,_,a,ha,g,v⟩
    obtain ⟨rfl,_,_,z⟩ := Ring.bounded g
    rw [z,writeCheck,Shuttle.physical,sameTime] at v
    refine ⟨_,_,t-a,g,?_,by omega⟩
    rw [z,Ring.physical]
    exact v
  rintro ⟨i,a,e,g,v,rfl⟩
  obtain ⟨rfl,f,_,z⟩ := Ring.bounded g
  refine ⟨_,by omega,a,by omega,g,?_⟩
  rw [z,writeCheck,Nat.add_sub_cancel_left,Shuttle.physical,sameTime]
  rwa [z,Ring.physical] at v

def runAt (d : Bank) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | m+1, x, t => someUpTo t fun a =>
      eventAt d x a && runAt d m (q.after x a) (t-a)

def launched (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun m => runAt d m x t

def trial (d : Bank) (r : Int) (x : Row) (t : Nat) :=
  launched d x t && q.after x t r

theorem runCheck {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : Ring.State (p:=p) c x) (m t : Nat) :
    runAt (compile p) m x t=true ↔ Ring.Runs (Ring.compile p) x m t := by
  induction m generalizing c x t with
  | zero => exact Ring.runCheck n h 0 t
  | succ m ih =>
    have u (a : Nat) : eventAt (compile p) x a=true ↔ Ring.Event (Ring.compile p) x a := by
      obtain ⟨_,_,rfl⟩ := h
      exact eventCheck ..
    simp only [runAt,anyBound,Bool.and_eq_true,u]
    constructor
    · rintro ⟨a,f,g,v⟩
      rw [ih (Ring.nextState n h g)] at v
      have := Ring.Runs.more g v
      rwa [Nat.add_sub_of_le f] at this
    intro r
    cases r with
    | @more _ a _ b g v =>
      refine ⟨a,by omega,g,?_⟩
      rw [Nat.add_sub_cancel_left,ih (Ring.nextState n h g)]
      exact v

theorem preserved {p : Target} (n : p.prog.size=3) (w : Word) (t : Nat) :
    trial (compile p) (line p.mark.val) (code.row w) t=
      Ring.trial (Ring.compile p) (line p.mark.val) (code.row w) t := by
  rw [Bool.eq_iff_iff]
  simp only [trial,Ring.trial,Bool.and_eq_true,launched,Ring.launched,anyBound,
    runCheck n (Ring.init p w),Ring.runCheck n (Ring.init p w)]

theorem correct (p : Target) (n : p.prog.size=3) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, trial (compile p) (line p.mark.val) (code.row w) t=true := by
  simp only [preserved n]
  exact Ring.correct p n w

theorem pilot (w : Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ t, trial (compile Plan.pilot) 119 (code.row w) t=true :=
  correct Plan.pilot rfl w

end Rule30.Rotor.Front.Pair.Compass.Beam
