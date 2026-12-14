import Rule30.TransitTimedQueue

/-!
On the same installed Ring carriers, use the timed tests at every
launch and every append. The marked signal retains its old ray
and the complete set of recognized times.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Timed.Hex
open Pulse (Word)
open Plan (Target)
open CTS (Config next initial)
open Queue (someUpTo anyBound)
open Ring (row code line)
open Shuttle (Bank choose compile)
open HeadPilot (q)

def event (d : Bank) (x : Row) (t : Nat) :=
  someUpTo t fun j => someUpTo t fun a => pop x j a &&
    write (q.after x a) (choose d x) (t-a)

theorem checked (j : Nat) (w : Word) (r : Nat → Word) (t : Nat) :
    event (Shuttle.bank r) (row j w) t=true ↔ Ring.Event (Ring.bank r) (row j w) t := by
  simp only [event,anyBound,Bool.and_eq_true,popCheck,Shuttle.physical,Ring.Event,Ring.physical]
  constructor
  · rintro ⟨i,_,a,ha,g,v⟩
    obtain ⟨_,_,_,z⟩ := Ring.bounded g
    refine ⟨i,a,t-a,g,?_,by omega⟩
    rw [z,equivalent] at v
    rw [z];exact v
  rintro ⟨i,a,e,g,v,rfl⟩
  obtain ⟨_,h,_,z⟩ := Ring.bounded g
  exact ⟨i,by omega,a,by omega,g,by rw [z,equivalent,Nat.add_sub_cancel_left,←z];exact v⟩

def runAt (d : Bank) : Nat → Row → Nat → Bool
  | 0, _, t => decide (t=0)
  | m+1, x, t => someUpTo t fun a => event d x a && runAt d m (q.after x a) (t-a)

def trial (d : Bank) (r : Int) (x : Row) (t : Nat) :=
  (someUpTo t fun m => runAt d m x t) && q.after x t r

theorem same {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : Ring.State (p:=p) c x) (m t : Nat) :
    runAt (compile p) m x t=Ring.runAt (Ring.compile p) m x t := by
  induction m generalizing x c t with
  | zero => rfl
  | succ m ih =>
    have e (a : Nat) : event (compile p) x a=true ↔ Ring.Event (Ring.compile p) x a := by
      obtain ⟨_,_,rfl⟩ := h
      exact checked ..
    have f (a : Nat) : Ring.eventAt (Ring.compile p) x a=true ↔ Ring.Event (Ring.compile p) x a := by
      obtain ⟨_,_,rfl⟩ := h
      exact Ring.eventCheck ..
    rw [Bool.eq_iff_iff]
    simp only [runAt,Ring.runAt,anyBound,Bool.and_eq_true,e,f]
    constructor <;> rintro ⟨a,u,g,v⟩ <;> refine ⟨a,u,g,?_⟩
    · rwa [ih (Ring.nextState n h g)] at v
    rwa [ih (Ring.nextState n h g)]

theorem correct (p : Target) (n : p.prog.size=3) (w : Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ t, trial (compile p) (line p.mark.val) (code.row w) t=true := by
  rw [Ring.correct p n]
  simp only [trial,Ring.trial,Ring.launched,same n (Ring.init p w)]

theorem pilot (w : Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ t, trial (compile Plan.pilot) 119 (code.row w) t=true :=
  correct Plan.pilot rfl w

end Rule30.Rotor.Front.Pair.Compass.Timed.Hex
