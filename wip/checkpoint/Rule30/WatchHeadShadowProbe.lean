import Rule30.WatchHeadShadowDigits

/-! Every tap above level zero has a phase at which it can
steer a change and a subsequent local read in at most three ticks.
The argument uses only its complement and the immediate upper return. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

def Probe (x : Row) (r : Int) :=
  x (r+1)=false ∧ (x (r+2)=true ∨ frame x 1 (r+1)=true)

variable {x : Row} {r : Int} {p : Nat}

theorem constantUpper (h : frame x p (r+1)=x (r+1))
    (a : ∀ i<p,¬Probe (frame x i) r) (t : Nat) (l : t<p) :
    (frame x t (r+1) || frame x t (r+2))=x (r+1) := by
  have f (i : Nat) (u : i<p) (g : frame x i (r+1)=false) :
      frame x i (r+2)=false ∧ frame x (i+1) (r+1)=false := by
    rw [add]
    exact ⟨Bool.eq_false_iff.mpr (fun b => a i u ⟨g,.inl b⟩),
      Bool.eq_false_iff.mpr (fun b => a i u ⟨g,.inr b⟩)⟩
  have pass (i : Nat) (g : frame x i (r+1)=false) (d : Nat) (b : i+d≤p) :
      frame x (i+d) (r+1)=false := by
    induction d with
    | zero => exact g
    | succ d ih => exact (f (i+d) (by omega) (ih (by omega))).2
  cases c : frame x t (r+1) with
  | false =>
    have k := pass t c (p-t) (by omega)
    rw [Nat.add_sub_of_le (by omega),h] at k
    rw [k,(f t l c).1]
    rfl
  | true =>
    cases b : x (r+1) with
    | true => rfl
    | false =>
      have k := pass 0 (by rw [origin,b]) t (by omega)
      rw [Nat.zero_add,c] at k
      contradiction

theorem exposed (h : Rightmost (frame x p) x r) (even : p%2=0) :
    ∃ t<p,Probe (frame x t) r := by
  apply Classical.byContradiction
  intro f
  have a : ∀ i<p,¬Probe (frame x i) r := fun i l g => f ⟨i,l,g⟩
  have b (t : Nat) (l : t<p) :
      frame x (t+1) r=(frame x t r ^^ x (r+1)) := by
    rw [add,HeadGauge.tick,constantUpper (h.2 _ (by omega)) a _ l]
  have c (n : Nat) (l : 2*n≤p) : frame x (2*n) r=x r := by
    induction n with
    | zero => rw [Nat.mul_zero,origin]
    | succ n ih =>
      rw [show 2*(n+1)=2*n+1+1 by omega,b _ (by omega),b _ (by omega),ih (by omega)]
      simp
  have v : 2*(p/2)=p := by simpa only [even,Nat.zero_add] using Nat.mod_add_div p 2
  have q := c (p/2) (by omega)
  rw [v] at q
  exact h.1 q

namespace Receiver

theorem exposedAt (e : Receiver) (i : Nat) (l : 0<i) :
    ∃ u<spacing i,Probe (frame e.seed u) (e.ray i) := by
  apply exposed (e.changed i)
  cases i with
  | zero => omega
  | succ i => rw [spacing,Nat.pow_succ];omega

end Receiver

end Rule30.HeadShadow
