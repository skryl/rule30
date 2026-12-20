import Rule30.BobbinRelayRailTwentyThreeWatchWave

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

/-!
One selector controls propagation through any specified finite
chain. The arrival at each earlier window recurs with one common
period. The quiet setting protects the selected window and every
window farther west.
-/

variable {a : Data} {k r i j t u : Nat}

theorem order (h : i≤j)
    (w : Arrival (Switch.gap k a r) a i u) (e : Arrival (Switch.gap k a r) a j t) :
    u+186*(j-i)≤t := by
  have l := offset (Nat.le_refl i) (start_ok k r a i) w.hit
  have m := offset h (T:=u-1) (fun q g => w.prior q (by omega)) e.hit
  omega

theorem wave (h : ∃t,alarm (probe (Switch.gap k a r) j t)=true) :
    ∃ p : Nat,0<p ∧ ∀i≤j,∃t,23*k+186*i<t ∧
      Arrival (Switch.gap k a r) a i t ∧
      ∀m,alarm (probe (Switch.gap k a r) i (t+p*m))=true := by
  obtain ⟨n,l⟩ := h
  refine ⟨Switch.span k r (372*j+179),Nat.mul_pos (by decide) (Nat.two_pow_pos _),?_⟩
  intro i g
  obtain ⟨t,_,_,w⟩ := upstream g l
  have e := offset (Nat.zero_le i) (start_ok k r a 0) w.hit
  refine ⟨t,by omega,w,?_⟩
  intro m
  have localize : Switch.Local (372*j+179) (Switch.monitor i).test := by
    intro x y eq
    apply (Switch.monitor i).localize
    intro s u v; exact eq s (by simp only [Switch.monitor] at u;omega) v
  exact (Switch.timed localize k r a t m).trans w.hit

theorem chain (k : Nat) (a : Data) (j : Nat) :
    (∀i≥j,∀ t,probe (Switch.row k a j false) i t=expected a i t) ∧
    ∃ p : Nat,0<p ∧ ∀i≤j,∃t,23*k+186*i<t ∧
      Arrival (Switch.row k a j true) a i t ∧
      ∀m,alarm (probe (Switch.row k a j true) i (t+p*m))=true := by
  constructor
  · intro i h t
    have w : accurate (Switch.row k a j false) a j t :=
      fun q _ => Switch.silent k a j q
    exact protects h w t (by omega)
  apply wave (j:=j)
  exact (Switch.ready k a j).pair.1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Watch
