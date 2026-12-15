import Rule30.CompassBellCrestCode
import Rule30.WatchHeadContact

/-!
The source matches one fixed finite record. Westgoing 01 pairs in
the actual Rule 30 evolution then suffice to find its collision. The
record area never extends to the growing part of the machine.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

open Port (margin carry raw_profile raw_iff tap_zero)

def origin (d : Word) : Int := -↑(margin d)

def start (d : Word) (x : Row) := ∀ i, origin d≤i → i≤0 → x i=master d i

def passes (d : Word) (x : Row) (n : Nat) :=
  start d x ∧ HeadContact.Reaches x (origin d) n ∧ HeadContact.probe x (origin d) n=false

def crash (d : Word) (x : Row) (n : Nat) :=
  start d x ∧ HeadContact.Stops x (origin d) n

def distance (d : Word) (k : Nat) := (origin d-Port.tap d k).toNat

def cycle (k : Nat) := 416*2^k

theorem twice (k : Nat) : cycle (k+1)=2*cycle k := by
  rw [cycle,cycle,Nat.pow_succ]
  omega

theorem nonzero (k : Nat) : 0<cycle k := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

variable {d : Word} {k : Nat} {x : Row}

theorem start.high (s : start d x) : x (origin d)=true :=
  (s _ (Int.le_refl _) (by unfold origin;omega)).trans (Port.edge d).1

theorem deeper (l : margin d≤k+12) :
    0<distance d k ∧ origin d-↑(distance d k)=Port.tap d k := by
  have h := (carry d).upper k
  have a := Port.under d 0
  unfold distance origin
  omega

theorem returns (d : Word) (k t : Nat) :
    Port.matchTo d k (frame (master d) t) ↔ cycle k ∣ t :=
  (raw_profile ..).symm.trans (raw_iff ..)

theorem physical (l : margin d≤k+12) (t : Nat) :
    passes d (frame (master d) t) (distance d k) ↔ cycle (k+1) ∣ t := by
  obtain ⟨h,r⟩ := deeper l
  have a := (carry d).lower k
  constructor
  · rintro ⟨s,c,e⟩
    have y := (HeadContact.reaches_iff s.high).mp c
    rw [y.read s.high h,r] at e
    rw [cycle,←raw_iff d,Port.raw,Bool.and_eq_true,decide_eq_true_eq]
    have b := (Port.bounds d).1
    refine ⟨?_,?_⟩
    · rw [Port.guard,Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨(s _ (by unfold origin;omega) (Int.le_refl _)).trans
        ((Port.upper d 0 (by decide)).trans Bridge.edge.1),fun i => ?_⟩
      rw [s _ (by unfold origin;omega) (by omega),Port.upper _ _ (by omega),
        Bridge.edge.2 _ (by omega)]
    intro i
    have u := Port.under d i.val
    by_cases q : origin d≤Port.tap d i.val
    · exact (s _ q (by omega)).trans (tap_zero ..)
    by_cases v : i.val=k
    · rwa [v]
    have f := (carry d).earlier (show i.val<k by omega)
    exact y _ (by omega) (by omega)
  intro div
  have m := (returns d (k+1) t).mpr div
  unfold Port.matchTo Port.cut at m
  have s : start d (frame (master d) t) := fun i lo hi => m i (by omega) hi
  have c : HeadContact.Clear (frame (master d) t) (origin d) (distance d k) := by
    intro i lo hi
    exact (m i (by omega) (by unfold origin at hi;omega)).trans ((Port.edge d).2 i hi)
  exact ⟨s,(HeadContact.reaches_iff s.high).mpr c,by
    rw [c.read s.high h,r,m _ (by omega) (by have := Port.under d k;omega),tap_zero]⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
