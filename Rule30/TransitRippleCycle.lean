import Rule30.TransitRippleControl

/-!
Every orbit of the five-digit code has one outgoing borrow in
eight commands. Use that point to fix the phase and choose an
initial patch for the unbounded part of the register.
-/
namespace Rule30.Transit.Ripple
open Ruler (frame)

def Low.iter (q : Low) : Nat → Low
  | 0 => q
  | n+1 => (q.iter n).next

def Low.wait (q : Low) := Odometer.first (fun i => (q.iter i).active) 7
def Low.root (q : Low) := q.iter q.wait
def Low.phase (q : Low) := 8-q.wait

namespace Low
variable (q : Low)

private abbrev schedule (z : Low) : Prop :=
  z.iter 8=z ∧ (z.iter 4).d= !z.d ∧
  z.root.active=true ∧ z.root.iter z.phase=z ∧
  z.next.root=z.root ∧ (z.active=true ↔ z.phase=8) ∧
  (z.active=true → z.root=z) ∧
  z.next.phase=(if z.active then 1 else z.phase+1)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem clock : schedule q := by
  cases q
  exact (show ∀ a b d e h : Bool, schedule ⟨a,b,d,e,h⟩ by decide +kernel) _ _ _ _ _

theorem eight : q.iter 8=q := q.clock.1
theorem opposite : (q.iter 4).d= !q.d := q.clock.2.1
theorem live : q.root.active=true := q.clock.2.2.1
theorem back : q.root.iter q.phase=q := q.clock.2.2.2.1
theorem stable : q.next.root=q.root := q.clock.2.2.2.2.1
theorem carry : q.active=true ↔ q.phase=8 := q.clock.2.2.2.2.2.1
theorem start : q.active=true → q.root=q := q.clock.2.2.2.2.2.2.1
theorem step : q.next.phase=(if q.active then 1 else q.phase+1) :=
  q.clock.2.2.2.2.2.2.2

theorem bounds : 1≤q.phase ∧ q.phase≤8 := by
  have le : q.wait≤7 := (Odometer.first_spec ..).1
  unfold phase
  omega

theorem root_edge : Center.Edge q.root.seed 15 := by
  obtain ⟨d,e,c⟩ := q.root.ready.borrow.mp q.live
  refine ⟨d,fun j l => ?_⟩
  rcases show j=14 ∨ j=13 ∨ j<13 by omega with rfl|rfl|h
  · exact e
  · exact c
  simp [seed,show ¬13≤j by omega]

theorem iter_add (i j : Nat) : q.iter (i+j)=(q.iter i).iter j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,iter,ih,iter]

theorem cycles (n : Nat) : q.iter (8*n)=q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,iter_add,ih,eight]

theorem pulse (n : Nat) (h : q.active=true) :
    (q.iter n).active=true ↔ 8∣n := by
  rw [carry,Nat.dvd_iff_mod_eq_zero]
  by_cases div : n%8=0
  · have c : q.iter n=q := by rw [show n=8*(n/8) by omega,cycles]
    rw [c];exact iff_of_true (q.carry.mp h) div
  have t' : (q.iter n).phase=n%8 := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [iter,step]
      by_cases b : n%8=0
      · have c : q.iter n=q := by rw [show n=8*(n/8) by omega,cycles]
        rw [c,h,if_pos rfl];omega
      have ne : ¬(q.iter n).active=true := by rw [carry,ih b];omega
      rw [if_neg ne,ih b];omega
  omega

end Low

theorem Ready.iter {x : Row} {q : Low} (r : Ready x q) (k : Nat) :
    Ready (frame x (128*k)) (q.iter k) := by
  induction k with
  | zero => simpa [Low.iter,Ruler.origin]
  | succ k ih => rw [Nat.mul_succ,Ruler.add,Low.iter];exact ih.next

end Rule30.Transit.Ripple
