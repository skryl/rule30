import Rule30.TrackSpoolQuotientFieldRound

/-!
Causal diagnostics. A single-cell change at the sampled operand
changes the output. Changing the generated output changes a write
to a different ray and every later operand at the original address.
These are independent tests, never part of the unedited computation.
-/
namespace Rule30.TrackSpool.Quotient.Field
open Channel (flipAt)

theorem pair {x y : Row} {j : Int} (h : Rightmost y x j) (t : Nat)
    (e : run x t (j+↑t+1)=false) :
    run y t (j+↑t-1)≠run x t (j+↑t-1) ∨
    run y (t+1) (j+↑t)≠run x (t+1) (j+↑t) := by
  by_cases a : run y t (j+↑t-1)=run x t (j+↑t-1)
  · right
    have r := h.after t
    rw [run,run,step,step,localRule,localRule,a,r.2 (j+↑t+1) (by omega),e,Bool.or_false,Bool.or_false]
    exact fun k => r.1 (Bool.xor_right_inj.mp k)
  exact .inl a

namespace Port
variable (p : Port) (x : Row) (m : Nat)

def trial (a : Clock) : Row := flipAt (run x (p.tick m a)) (p.loc m a)
def later (a : Clock) (n : Nat) (f : Clock) :=
  run (p.trial x m a) (p.tick n f-p.tick m a) (p.loc n f)

theorem support (a : Clock) (j : Int) :
    p.trial x m a j≠run x (p.tick m a) j ↔ j=p.loc m a := by
  by_cases h : j=p.loc m a <;> simp [trial,flipAt,h]

theorem front (a : Clock) :
    Rightmost (p.trial x m a) (run x (p.tick m a)) (p.loc m a) :=
  ⟨(p.support x m a _).mpr rfl,fun j h => if_neg (by omega)⟩

theorem changes (a : Clock) (n : Nat) (f : Clock) (l : p.tick m a≤p.tick n f) :
    p.later x m a n f=(!p.read x n f) := by
  have h := ((p.front x m a).after (p.tick n f-p.tick m a)).1
  rw [←run_add,Nat.add_sub_of_le l,show p.loc m a+↑(p.tick n f-p.tick m a:Nat)=p.loc n f by
    unfold loc;omega] at h
  exact (show ∀a b : Bool,a≠b → a=(!b) by decide) _ _ h

theorem neighbor {b : Bool} (h : Stream x p b) :
    let a := p.tick m signal
    let g := p.tick m gate
    let j := p.loc m gate
    let y := p.trial x m signal
    run y (g-a) (j-1)≠run x g (j-1) ∨
    run y (g-a+1) j≠run x (g+1) j := by
  have e := (p.ordered m).2.1
  have w := pair (p.front x m signal) (p.tick m gate-p.tick m signal) (by
    rw [←run_add,Nat.add_sub_of_le e,
      show p.loc m signal+↑(p.tick m gate-p.tick m signal:Nat)=p.loc m gate by unfold loc;omega]
    exact h.clear m)
  rw [←run_add,Nat.add_sub_of_le e,←run_add,←Nat.add_assoc,Nat.add_sub_of_le e,
    show p.loc m signal+↑(p.tick m gate-p.tick m signal:Nat)=p.loc m gate by unfold loc;omega] at w
  exact w

end Port

namespace Stream
variable {p : Port} {x : Row} {b : Bool}

theorem feedback (h : Stream x p b) (m : Nat) :
    p.read x (m+1) operand=(p.read x m signal ^^ !b) := by
  rw [h.output,h.input,h.input]
  have a : parity (m+1)=(!parity m) := Bool.eq_iff_iff.mpr (by simp [parity];omega)
  rw [a]
  cases parity m <;> cases b <;> rfl

theorem use_input (h : Stream x p b) (m : Nat) :
    p.later x m operand m signal=(b ^^ !p.read x m operand) := by
  rw [p.changes _ _ _ _ _ (Nat.le_of_lt (p.ordered m).1),h.output]
  cases b <;> cases p.read x m operand <;> rfl

theorem reread (h : Stream x p b) (m k : Nat) :
    p.later x m signal (m+1+k) operand=(!parity (m+1+k)) ∧
    p.later x m signal (m+1+k) signal=(b ^^ !parity (m+1+k)) := by
  have a : p.tick m signal<p.tick (m+1) operand :=
    Nat.lt_of_le_of_lt (p.ordered m).2.1 (p.ordered m).2.2
  have e : p.tick m signal≤p.tick (m+1+k) operand := by
    unfold Port.tick at *
    rw [Nat.mul_add]
    omega
  have f := (p.ordered (m+1+k)).1
  rw [p.changes _ _ _ _ _ e,p.changes _ _ _ _ _ (Nat.le_trans e (Nat.le_of_lt f)),h.output,h.input]
  cases b <;> cases parity (m+1+k) <;> decide

theorem return_edit (h : Stream x p b) (m : Nat) :
    p.later x m signal (m+1) operand=(!p.read x m signal ^^ !b) := by
  have e := (h.reread m 0).1
  rw [Nat.add_zero,←h.input,h.feedback] at e
  rw [e]
  cases p.read x m signal <;> cases b <;> rfl

end Stream
end Rule30.TrackSpool.Quotient.Field
