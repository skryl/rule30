import Rule30.CopperGuardSuffixCertificate
import Rule30.CompassQueueEncoding
/-!
A moving observer may inspect the entire current row and the absolute
age in a fixed master orbit.  Its only retained state is a member of
Fin m. It receives no continuing side channel from the input or reset date.
-/
namespace Rule30.Copper.GuardSuffix
variable {m : Nat}
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

structure Sensor (m : Nat) where
  init : Word → Fin m
  step : Nat → Row → Fin m → Option (Fin m)

structure Layout where
  seed : Row
  clock : Word → Nat
  code : Encoding
  prepared : ∀w, code.row w=frame seed (clock w)

variable (s : Sensor m) (L : Layout) (w : Word)

def watch (x : Row) (a : Nat) (i : Fin m) : Nat → Option (Fin m)
  | 0 => some i
  | t+1 => (watch x a i t).bind (s.step (a+t) (frame x t))

def alarm := ∃ t, watch s (L.code.row w) (L.clock w) (s.init w) t=none

def master : Filter m := fun t => s.step t (frame L.seed t)
def entry : Entry m := ⟨L.clock w,s.init w⟩

theorem seeded (t : Nat) :
    path (master s L) (entry s L w) (L.clock w+t)=
      watch s (L.code.row w) (L.clock w) (s.init w) t := by
  induction t with
  | zero => exact prior _ _ _ (Nat.le_refl _)
  | succ t ih =>
    rw [←Nat.add_assoc,later _ _ _ (show L.clock w≤L.clock w+t by omega),ih,
      watch,master,Ruler.add,←L.prepared]

theorem hit : Hit (master s L) (entry s L w) ↔ alarm s L w := by
  constructor
  · rintro ⟨t,h⟩
    by_cases e : t≤L.clock w
    · rw [prior _ _ _ e] at h
      contradiction
    exact ⟨t-L.clock w,by rw [←seeded,Nat.add_sub_of_le (by omega),h]⟩
  rintro ⟨t,h⟩
  exact ⟨_,(seeded s L w t).trans h⟩

def trial (zs : List (Entry m)) := classify (master s L) zs (entry s L w)

theorem reduction : ∃ zs : List (Entry m), zs.length≤m ∧
    ∀ v, Solves (trial s L v zs) (alarm s L v) := by
  obtain ⟨zs,b,h⟩ := certificate (master s L)
  refine ⟨zs,b,?_⟩
  intro v
  rw [←hit]
  exact (h _).2

end Rule30.Copper.GuardSuffix
