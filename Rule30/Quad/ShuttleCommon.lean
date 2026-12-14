import Rule30.Quad.ShuttleJoin

/-!
The same physical detector reads both answers. Each answer, even
in either diagnostic continuation, chooses the next writable port.
-/
namespace Rule30.Quad.Shuttle.Join
open Mux (near far)
open Radial (nor)

variable {x : Row} {a b c : Bool}

theorem Result.watch (h : Result x a) (r : Bool) :
    (Mux.watch true r).fires (run x 45) ↔ a=r := by
  have y : Ready (run x 45) 0 far near 0 := h.answer.accepted
  rw [Mux.home true (show if true then Ready (run x 45) 0 far near 0
    else Ready (run x 45) 0 near far 0 from y),h.delivered]

theorem Result.again (h : Result x a) :
    Selection (run x 627) 0 far near 0 a := by
  have z : Archive (run x 627) 0 far near 0 := h.answer.filed
  exact z.choice h.recorded

structure Delivery (x : Row) (v : Bool) : Prop where
  issued : run x 1644 29=v
  home : run x 1688 1=v
  detector : ∀ r, (Mux.watch true r).fires (run x 1688) ↔ v=r
  recorded : run x 2270 43=v
  reload : run x 2336 1=v
  controls : run x 3058 57=v
  next : Selection (run x 2270) 0 far near 0 v

theorem Route.deliver (h : Route x a b c) : Delivery x (if c then b else a) := by
  have y : Result (run x 1643) (if c then b else a) := by
    have z := h.result
    rw [arriving,proceed,read,←run_add] at z
    exact z
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show 1644=1643+1 by rfl,run_add]
    exact y.issued
  · rw [show 1688=1643+45 by rfl,run_add]
    exact y.delivered
  · rw [show 1688=1643+45 by rfl,run_add]
    exact y.watch
  · rw [show 2270=1643+627 by rfl,run_add]
    exact y.recorded
  · rw [show 2336=1643+693 by rfl,run_add]
    exact y.reloaded
  · rw [show 3058=1643+1415 by rfl,run_add]
    exact y.controls
  rw [show 2270=1643+627 by rfl,run_add]
  exact y.again

def value (p q a b : Bool) := if nor p q then b else a

set_option maxRecDepth 30000 in
theorem common (p q a b : Bool) :
    let x := start p q a b
    let v := value p q a b
    run x 3037 29=v ∧ run x 3081 1=v ∧
    (∀ r, (Mux.watch true r).fires (run x 3081) ↔ v=r) ∧
    run x 3663 43=v ∧ run x 3729 1=v ∧ run x 4451 57=v ∧
    Selection (run x 3663) 0 far near 0 v := by
  have h := (autonomous p q a b).deliver
  dsimp only
  rw [show 3037=1393+1644 by rfl,show 3081=1393+1688 by rfl,
      show 3663=1393+2270 by rfl,show 3729=1393+2336 by rfl,
      show 4451=1393+3058 by rfl]
  simp only [run_add]
  exact ⟨h.issued,h.home,h.detector,h.recorded,h.reload,h.controls,h.next⟩

set_option maxRecDepth 30000 in
theorem report (p q a b r : Bool) (t : Nat) (ht : t<4540) :
    (Mux.watch true r).fires (run (start p q a b) t) ↔
      (t=811 ∧ nor p q=r) ∨ (t=3081 ∧ value p q a b=r) := by
  have h := launch p q a b
  have e : run (start p q a b) 3081 1=value p q a b := (common p q a b).2.1
  rw [Mux.timed h.control,show Mux.moment true=811 by rfl]
  constructor
  · rintro ⟨a0,b0⟩
    rcases (show t=811 ∨ t=3081 by omega) with z|z
    · rw [z,h.home] at b0; exact .inl ⟨z,b0⟩
    rw [z,e] at b0; exact .inr ⟨z,b0⟩
  rintro (⟨rfl,g⟩|⟨rfl,g⟩)
  · exact ⟨rfl,h.home.trans g⟩
  exact ⟨rfl,e.trans g⟩

end Rule30.Quad.Shuttle.Join
