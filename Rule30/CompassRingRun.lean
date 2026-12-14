import Rule30.CompassRingState

/-!
A restarted run is a sequence of first-return commands. A single
fixed ray reports the marked one at exactly the marked source
launches, including for a marked instruction with empty output.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Ring
open CTS (Config initial next)
open Plan (Target)
open HeadPilot (q live)

inductive Runs (d : Bank) : Row → Nat → Nat → Prop
  | start {x} : Runs d x 0 0
  | more {x t m u} : Event d x t → Runs d (q.after x t) m u → Runs d x (m+1) (t+u)

theorem uniqueRun {d : Bank} {x : Row} {m t u : Nat}
    (a : Runs d x m t) (b : Runs d x m u) : t=u := by
  induction a generalizing u with
  | start => cases b;rfl
  | more f _ ih =>
    cases b with
    | more g v =>
      have e := eventUnique f g
      cases e
      rw [ih v]

theorem many {d : Bank} {x : Row} {m t : Nat} (r : Runs d x m t) : m≤t := by
  induction r with
  | start => exact Nat.le_refl _
  | more e _ ih => have := (progress e).1;omega

theorem invariant {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) {m t : Nat} (r : Runs (compile p) x m t) :
    State (p:=p) (iterateSource next c m) (q.after x t) := by
  induction r generalizing c with
  | start => rw [q.origin];exact h
  | more e _ ih =>
    rw [q.plus]
    exact ih (nextState n h e)

theorem sound {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) {m t : Nat} (r : Runs (compile p) x m t) :
    q.after x t (line p.mark.val)=true ↔ p.marked (iterateSource next c m) :=
  (controls n (invariant n h r)).2.2.2.2

theorem complete {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) {m : Nat} (a : p.marked (iterateSource next c m)) :
    ∃ t, Runs (compile p) x m t := by
  induction m generalizing c x with
  | zero => exact ⟨_,.start⟩
  | succ m ih =>
    have z : ¬CTS.halted c := fun f => Queue.silent f _ a
    obtain ⟨_,e⟩ := step h z
    obtain ⟨_,g⟩ := ih (nextState n h e) a
    exact ⟨_,.more e g⟩

theorem exactStep {p : Target} (n : p.prog.size=3) {c : Config p.prog} {x : Row}
    (h : State (p:=p) c x) (m : Nat) :
    p.marked (iterateSource next c m) ↔
      ∃ t, Runs (compile p) x m t ∧ q.after x t (line p.mark.val)=true := by
  constructor
  · intro a
    obtain ⟨t,g⟩ := complete n h a
    exact ⟨t,g,(sound n h g).mpr a⟩
  rintro ⟨_,g,a⟩
  exact (sound n h g).mp a

theorem marked (p : Target) (n : p.prog.size=3) (w : Pulse.Word) :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m t, Runs (compile p) (code.row w) m t ∧
        run (code.row w) (32*t) (line p.mark.val+↑(32*t:Nat))=true := by
  exact exists_congr (exactStep n (init p w))

theorem pilot (w : Pulse.Word) :
    Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
      ∃ m t, Runs (compile Plan.pilot) (code.row w) m t ∧
        run (code.row w) (32*t) (119+↑(32*t:Nat))=true :=
  marked Plan.pilot rfl w

end Rule30.Rotor.Front.Pair.Compass.Ring
