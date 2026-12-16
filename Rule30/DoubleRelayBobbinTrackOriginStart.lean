import Rule30.DoubleRelayBobbinTrackOriginSeed
import Rule30.CompassSpanTape

/-! The first high at laboratory site zero selects the exact Queue origin. The same fixed rule also covers partial preparation without knowing the amount of preparation. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Origin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Center (Edge)
set_option Elab.async false

/-- A fixed column's first high. The operational test needs one
remembered bit, recording whether a previous high has been seen. -/
def first (x : Row) (t : Nat) :=
  run x t 0=true ∧ ∀j<t,run x j 0=false

def poll (x : Row) : Nat → Bool
  | 0 => false
  | n+1 => poll x n || run x n 0

def pulse (x : Row) (t : Nat) := !poll x t && run x t 0

theorem checked (x : Row) (t : Nat) : pulse x t=true ↔ first x t := by
  have u : poll x t=false ↔ ∀i<t,run x i 0=false := by
    induction t with
    | zero => simp [poll]
    | succ t ih =>
      rw [poll,Bool.or_eq_false_iff,ih]
      constructor
      · rintro ⟨a,b⟩ i l
        by_cases h : i=t
        · rwa [h]
        exact a i (by omega)
      intro h
      exact ⟨fun i l => h i (by omega),h t (by omega)⟩
  rw [pulse,first,Bool.and_eq_true,Bool.not_eq_true',u,and_comm]

variable (p : CTS.Program) (w : Word)
local notation "T" => Queue.stamp p w

theorem unique_first {x : Row} {t s : Nat} (a : first x t) (b : first x s) : t=s := by
  rcases Nat.lt_trichotomy t s with h|h|h
  · exact False.elim (Bool.false_ne_true ((b.2 _ h).symm.trans a.1))
  · exact h
  exact False.elim (Bool.false_ne_true ((a.2 _ h).symm.trans b.1))

theorem fired {s : Nat} (l : s≤T) :
    first (run (seed p w) s) (T-s) := by
  constructor
  · have h := west p w T
    rw [Int.sub_self] at h
    rw [←run_add,Nat.add_sub_of_le l]
    exact h.1
  intro i g
  rw [←run_add]
  exact (west p w _).2 _ (by omega)

theorem release {s : Nat} (l : s≤T) (t : Nat) :
    pulse (run (seed p w) s) t=true ↔ s+t=T := by
  rw [checked]
  constructor
  · intro h
    have := unique_first h (fired p w l)
    omega
  intro h
  rw [show t=T-s by omega]
  exact fired p w l

theorem start (t : Nat) : pulse (seed p w) t=true ↔ t=T := by
  simpa only [run,Nat.zero_add] using release p w (Nat.zero_le T) t

theorem arrive {s t : Nat} (l : s≤T) (g : pulse (run (seed p w) s) t=true) :
    run (run (seed p w) s) t=ready p w := by
  rw [←run_add,(release p w l t).mp g]
  rfl

def decode (t : Nat) :=
  Span.Binary.tape ((t-1)/(Queue.panel p).P-1)

theorem recovered : decode p T=w := by
  rw [decode,Queue.stamp,Nat.add_sub_cancel,Nat.mul_div_cancel_left _
    (show 0<(Queue.panel p).P from (Queue.panel p).e.positive _),Queue.formula,Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel]
  exact Span.Binary.restored w

theorem first_data (t : Nat) (g : first (seed p w) t) : decode p t=w := by
  rw [(start p w t).mp ((checked ..).mpr g)]
  exact recovered ..

end Rule30.DoubleRelay.Bobbin.Track.Origin
