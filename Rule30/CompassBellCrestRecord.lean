import Rule30.CompassBellCrestBeam

/-!
One external place marker on the 01 pulses. A shorter or equal run
leaves the marker at its post. On a longer run the marker follows
the pulse to its first new collision. No depths are supplied to this
rule. The time and level variables in the proofs verify its motion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

open Port (margin carry)

def advances (d : Word) (x : Row) (post : Nat → Nat) (t : Nat) :=
  passes d (frame x t) (post t)

structure Trace (d : Word) (x : Row) (post : Nat → Nat) : Prop where
  first : 0<post 0 ∧ crash d x (post 0)
  hold : ∀ t, ¬advances d x post t → post (t+1)=post t
  move : ∀ t, advances d x post t →
    0<post (t+1) ∧ crash d (frame x t) (post (t+1))

theorem unique {d : Word} {x : Row} {p q : Nat → Nat}
    (h : Trace d x p) (g : Trace d x q) : p=q := by
  funext t
  induction t with
  | zero => exact HeadContact.Stops.unique h.first.1 g.first.1 h.first.2.2 g.first.2.2
  | succ t ih =>
    have e : advances d x p t ↔ advances d x q t := by rw [advances,advances,ih]
    by_cases u : advances d x p t
    · have l := h.move t u
      have r := g.move t (e.mp u)
      exact HeadContact.Stops.unique l.1 r.1 l.2.2 r.2.2
    rw [h.hold t u,g.hold t (fun v => u (e.mpr v)),ih]

theorem landing {d : Word} {k : Nat} (l : margin d≤k+12) :
    0<distance d k ∧ crash d (frame (master d) (cycle k)) (distance d k) := by
  obtain ⟨a,e⟩ := deeper l
  have g := carry d k
  have s : start d (frame (master d) (cycle k)) := fun i hi _ => g.2 _ (by omega)
  refine ⟨a,s,(HeadContact.stops_iff s.high a).mpr ⟨?_,?_⟩⟩
  · intro i lo hi
    exact (g.2 i (by omega)).trans ((Port.edge d).2 i hi)
  rw [e,←Bool.not_eq_false]
  exact fun h => g.1 (h.trans (Port.tap_zero ..).symm)

def entry (d : Word) (m : Nat) := frame (master d) (cycle m)

def level (m : Nat) : Nat → Nat
  | 0 => m
  | t+1 => let k := level m t
           if cycle m+t=cycle (k+1) then k+1 else k

def current (d : Word) (m t : Nat) := distance d (level m t)

variable (m t : Nat)

theorem window :
    m≤level m t ∧
    cycle (level m t)≤cycle m+t ∧
    cycle m+t≤cycle (level m t+1) ∧
    (0<t → cycle (level m t)<cycle m+t) := by
  induction t with
  | zero =>
    have := twice m
    rw [level]
    omega
  | succ t ih =>
    have h := nonzero (level m t+1)
    have e := twice (level m t+1)
    rw [level]
    split <;> omega

variable {d : Word} {m : Nat}

theorem extension (l : margin d≤m+12) (t : Nat) :
    advances d (entry d m) (current d m) t ↔ cycle m+t=cycle (level m t+1) := by
  obtain ⟨a,_,b,_⟩ := window m t
  rw [advances,current,entry,←Ruler.add,physical (Nat.le_trans l (Nat.add_le_add_right a 12))]
  exact ⟨fun h => Nat.le_antisymm b
    (Nat.le_of_dvd (Nat.add_pos_left (nonzero m) _) h),fun h => h ▸ Nat.dvd_refl _⟩

theorem activeTrace (l : margin d≤m+12) : Trace d (entry d m) (current d m) := by
  refine ⟨landing l,?_,?_⟩
  · intro u h
    rw [current,level]
    rw [if_neg (fun e => h ((extension l u).mpr e))]
    rfl
  intro u h
  have a := (extension l u).mp h
  have b := (window m u).1
  rw [current,level]
  rw [if_pos a,entry,←Ruler.add,a]
  exact landing (by omega)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
