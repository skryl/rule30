import Rule30.CompassBellApertureSevenSoundMoving

/-! Positive-duration simulation on the actual Queue command
boundaries. Even the final command begins on a healthy oscillator. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Current
open Rotor.Front.Pair.Compass.Queue
open Flare
open SparseTag

def start (xs : Bits) (n : Nat) (b : Bool) (i : Nat) :=
  Record.stamp (Tide.raw xs n b) i
def scene (xs : Bits) (n : Nat) (b : Bool) (i : Nat) :=
  run (physical xs n b) (start xs n b i)

variable {xs : Bits} {n i : Nat} {b : Bool}

theorem last (xs : Bits) (n : Nat) :
    start xs n true (Tide.index xs.length n)=Tide.time xs n :=
  Tide.exactTime xs n

theorem time (xs : Bits) (n : Nat) (b : Bool) (i : Nat) :
    start xs n b i=(clock xs n b).P*Focus.Path.elapsed prog (Tide.raw xs n b) i := rfl

theorem positive (h : Live xs n b i) : start xs n b i<start xs n b (i+1) := by
  obtain ⟨_,_,t,l,_,q,_⟩ := advancing xs n b h
  rw [time,time,←q]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (clock xs n b).positive

theorem bound (h : Live xs n true i) : start xs n true i≤Tide.time xs n := by
  rw [←last]
  rcases Nat.lt_or_eq_of_le (h rfl) with u|u
  · rw [time,time]
    exact Nat.le_of_lt (Nat.mul_lt_mul_of_pos_left
      (Focus.Path.earlier (loaded xs n true) (w:=Tide.raw xs n true)
        rfl (Tide.path xs n).live u) (clock xs n true).positive)
  rw [u]
  exact Nat.le_refl _

theorem phase (h : Live xs n b i) (t : Nat) (l : t≤start xs n b i) :
    face (run (physical xs n b) t)=beat t := by
  cases b
  · exact Shell.silent (entered xs n false) t
  have q := Shell.untouched (entered xs n true)
  have u := bound h
  exact normal (Quiet.lower (s:=physical xs n true) (t:=t)
    (fun j g => q j (by omega)) (Shell.start (entered xs n true)))

theorem later (h : Live xs n b i) (g : ¬Mark (tape xs n b i)) : Live xs n b (i+1) := by
  intro e
  subst b
  have l := h rfl
  have q : i≠Tide.index xs.length n := fun p => g (p.symm ▸ Tide.marked xs n)
  omega

inductive Rel : SparseTag.State → Row → Prop where
  | read (xs : Bits) (n : Nat) (b : Bool) (i : Nat) (h : Live xs n b i) :
      Rel (tape xs n b i) (scene xs n b i)

theorem finish {s : SparseTag.State} {x : Row} (r : Rel s x) (g : Mark s) : alarmBit.eventually x := by
  cases r with
  | read xs n b i h =>
    cases b
    · exact False.elim ((Tide.sustained xs n i).2 g)
    have q := Shell.broken (entered xs n true)
    have u := bound h
    refine ⟨Shell.date (Tide.time xs n) 0-start xs n true i,?_⟩
    rw [scene,←run_add,Nat.add_sub_of_le (by unfold Shell.date;omega)]
    exact q.first.1

theorem advance {s : SparseTag.State} {x : Row} (r : Rel s x) (g : ¬Mark s) :
    ∃ t,0<t ∧ Rel (CTS.next s) (run x t) ∧ ∀ j<t,¬alarmBit.fires (run x j) := by
  cases r with
  | read xs n b i h =>
    have z := later h g
    have p := positive h
    refine ⟨start xs n b (i+1)-start xs n b i,by omega,?_,?_⟩
    · have a : CTS.next (tape xs n b i)=tape xs n b (i+1) := (Focus.Path.successor ..).symm
      rw [a,scene,←run_add,Nat.add_sub_of_le (by omega)]
      exact .read _ _ _ _ z
    intro j l e
    rw [scene,←run_add] at e
    exact ordinary _ ((phase z _ (by omega)).symm.trans ((alarmBit_iff _).mp e))

def sim : Simulation (@CTS.next prog) SparseTag.target.marked alarmBit where
  Rel := Rel
  finish := finish
  advance := advance

theorem initialized (xs : Bits) (n : Nat) (b : Bool) :
    sim.Rel (CTS.initial prog (Tide.raw xs n b)) (code.row (Tide.raw xs n b)) := by
  rw [encoded]
  have e : scene xs n b 0=physical xs n b := by
    rw [scene,time]
    simp [Focus.Path.elapsed,Focus.Path.state,iterateSource,CTS.initial,run]
  rw [←e]
  exact Rel.read xs n b 0 (fun _ => Nat.zero_le _)

end Rule30.Watched.Control.Seven.Edge.Sound.Current
