import Rule30.ForwardTandem
import Rule30.ForwardPulseGate

/-!
At a strobe one extra bit about the current right half-row suffices.
It tests if all its ones fit inside d+4 consecutive sites. The test
is invariant under translation of the entire observation. Its
language is zeros, a block of at most d+4 bits, then zeros.
-/
namespace Rule30.ForwardDuet
open Ruler (frame)
open Rotor.Front.Pair.Compass
open Queue (panel data stop)
open CTS (Program)
open ForwardDelay (view)
open ForwardPulse (Sensor side)
open ForwardTandem (blank clear)

def narrow (d : Nat) (x : Row) (r : Int) :=
  ∀ i, r≤i → x i=true → ∀ j, i+↑d+3<j → x j=false

def signal (d : Nat) (s : Sensor) :=
  match s.control with
  | .held _ => narrow d s.scene (side s.control)
  | _ => False

theorem shift (d : Nat) (x : Row) (t : Nat) (r i : Int) :
    narrow d (view x t r) i ↔ narrow d (frame x t) (r+i) := by
  constructor
  · intro h k u z j v
    have g : view x t r (k-r)=true := by rw [view,show r+(k-r)=k by omega,z]
    have e := h _ (by omega) g (j-r) (by omega)
    rwa [view,show r+(j-r)=j by omega] at e
  intro h k u z j v
  exact h (r+k) (by omega) z (r+j) (by omega)

theorem edge (p : Program) (s : Nat) :
    (panel p).stream s (stop p)=true ∧ ∀ i>stop p, (panel p).stream s i=false := by
  have h : ∀ i>stop p, (panel p).e.seed i=false := HeadSplit.above _ _
  have z : (panel p).e.seed (stop p)=true := by
    change HeadSplit.header (data p).length (Watched.pack (data p)) (stop p)=true
    simp [HeadSplit.header,stop]
  rw [(panel p).fromSeed]
  obtain ⟨a,b⟩ := Pulse.dark h ((panel p).P*s+1)
  exact ⟨a.trans z,b⟩

theorem marker (p : Program) (s : Nat) (r : Int) :
    narrow (data p).length ((panel p).stream s) r ↔
      blank ((panel p).stream s) r=true := by
  obtain ⟨a,b⟩ := edge p s
  rw [clear]
  constructor
  · intro h i lo hi
    by_cases u : (panel p).stream s i=true
    · have z := h _ lo u (stop p) (by unfold stop;omega)
      rw [a] at z;contradiction
    simp [u]
  intro h i lo u j v
  have e : -2≤i := by
    by_cases f : i< -2
    · have g := h _ lo f
      rw [u] at g;contradiction
    omega
  exact b _ (by unfold stop;omega)

end Rule30.ForwardDuet
