import Rule30.DoubleRelayBobbinTrackPostFlashAlarm
import Rule30.FlarePinMovie

/-! Evaluate exactly the same four-bit function on two physical movies.
The first is autonomous. The second has one toggle, then ordinary
Rule 30 forever. Even the pre-toggle prefix is part of both verdicts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash
open Rotor.Front.Pair.Compass.Queue.Flare
open Pin.Passage (witness splice retained carries Open)
set_option Elab.async false

def signal (x : Row) (u : Nat) := alarm (run x u)

def toggle (x : Row) (t : Nat) (a : Int) (u : Nat) :=
  if u<t then signal x u else signal (Quiet.Beam.veto x t a) (u-t)

structure Service (f : Nat → Bool) (bit : Bool) (due : Nat) : Prop where
  clear : bit=false → ∀u,f u=false
  start : bit=true → f due=true ∧ ∀u<due,f u=false
  late : bit=true → ∀cut,∃r,cut≤r ∧ f r=true ∧
    (if cut≤due then r=due else 2*(r-cut)≤cut-due+158)

theorem Service.read {f : Nat → Bool} {b : Bool} {d : Nat} (q : Service f b d) (cut : Nat) :
    (∃r,cut≤r ∧ f r=true) ↔ b=true := by
  constructor
  · rintro ⟨r,_,e⟩
    cases h : b with
    | false => exact False.elim (Bool.false_ne_true ((q.clear h r).symm.trans e))
    | true => rfl
  intro p
  obtain ⟨r,l,e,_⟩ := q.late p cut
  exact ⟨r,l,e⟩

variable {x : Row} {a p : Int} {t d k : Nat}

theorem port (w : Pin.Port (run x k) p) (g : Pin.Fits k p) :
    Service (signal x) (run x k p) (k+2*p.toNat-3) := by
  have q := g.ready w
  have z (h : run x k p=true) := (exact q).mpr (Pin.arrival g w h).2
  exact ⟨fun h => quiet q (Pin.shut g w h), z, fun h => bound q (z h)⟩

/-- Matching the full stationary output is enough. The proof's
preimage is absent from the actual intervention experiment. -/
theorem coincide (w : Pin.Port (run x k) p)
    (w' : Pin.Port (run (witness x t a) k) p) (g : Pin.Fits k p) (l : t≤k) :
    toggle x t a=signal (witness x t a) := by
  funext u
  rw [toggle]
  split
  · next h =>
    have eq (j : Int) (v : j<13) : run x u j=run (witness x t a) u j := by
      rw [g.exterior w (show u≤k by omega) j v,g.exterior w' (show u≤k by omega) j v]
    rw [signal,signal,alarm,alarm,eq _ (by decide),eq _ (by decide),eq _ (by decide),eq _ (by decide)]
  · next h =>
    rw [signal,signal,←splice x t a,←run_add,Nat.add_sub_of_le (by omega)]

theorem open_path (w : Pin.Port (run x (t+d)) (a-↑d)) (g : Pin.Fits (t+d) (a-↑d))
    (h : Open x t a d) :
    Service (toggle x t a) (!run x (t+d) (a-↑d)) (t+d+2*(a-↑d).toNat-3) := by
  rw [coincide w (retained w) g (by omega),←carries h (Nat.le_refl d)]
  exact port (retained w) g

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash
