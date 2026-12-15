import Rule30.CompassBellCrestEvents

/-!
In each nonempty operation, a new append instruction arrives at
the pulse source in the same band as the original opening. Until
then no longer pulse can arrive at the post. All intermediate
record advances are accounted for below.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open Port (master)
open Port.Signal (size grow steps nextWord)

def band (B : Nat) (w : Word) (t : Nat) := level (base B w) t+1

def struck (B : Nat) (d w : Word) (t : Nat) :=
  report d (board B d w) (place B d w) t

theorem upperBand {m t v : Nat}
    (pos : 0<t) (le : cycle m+t≤cycle v) : level m t+1≤v := by
  have h := (window m t).2.2.2 pos
  rcases Nat.lt_trichotomy (level m t) v with a|a|a
  · omega
  · rw [a] at h;omega
  have := increasing a
  omega

theorem lowerBand {m t v : Nat}
    (hi : cycle v<2*(cycle m+t)) : v≤level m t+1 := by
  have h := (window m t).2.2.1
  by_cases e : v≤level m t+1
  · exact e
  have u := twice (level m t+1)
  by_cases f : v=level m t+1+1
  · rw [f] at hi;omega
  have q := increasing (show level m t+1+1<v by omega)
  omega

variable {B : Nat} {d w : Word} (s : Ready B d w) (p : Target) (j : Nat)
include s

theorem Ready.sees (t : Nat) :
    struck B d w t ↔ cycle (base B w)+t=cycle (band B w t) :=
  ((activeTrace s.fits).cell t).trans (extension s.fits t)

theorem Ready.step (t : Nat) :
    (struck B d w t ∧ band B w (t+1)=band B w t+1) ∨
    (¬struck B d w t ∧ band B w (t+1)=band B w t) := by
  simp only [s.sees,band]
  rw [level]
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  exact Or.inr ⟨by assumption,rfl⟩

theorem Ready.positiveTick : 0<tick B p w j := by
  by_cases e : j=0
  · rw [e]
    have u := s.ages p 0
    have a := (major B p w 0 s.input).1
    rw [←s.first p,twice] at a
    omega
  have a := s.enoughTime p j
  omega

theorem Ready.bandAt (ne : steps p w j≠[]) :
    band B w (tick B p w j)=top B p w j := by
  have a := major B p w j ne
  rw [←s.ages p j] at a
  exact Nat.le_antisymm (upperBand (s.positiveTick p j) a.2.1) (lowerBand a.1)

theorem Ready.atOpen (ne : steps p w j≠[]) :
    struck B d w (tick B p w j) ↔ last p w j := by
  rw [s.sees,s.ages,s.bandAt p j ne]
  exact (major B p w j ne).2.2

theorem Ready.room (ne : steps p w j≠[]) (ordinary : ¬last p w j) :
    cycle (base B w)+sent B d p w j<cycle (top B p w j) := by
  have a := spare B p w j ne ordinary
  have u := s.ages p j
  have f := s.small j
  unfold sent
  omega

theorem Ready.waiting {t : Nat} (ne : steps p w j≠[]) (ordinary : ¬last p w j)
    (lo : tick B p w j≤t) (hi : t≤sent B d p w j) :
    band B w t=top B p w j ∧ ¬struck B d w t := by
  have a := (major B p w j ne).1
  have h := s.room p j ne ordinary
  have u := s.ages p j
  have f := s.positiveTick p j
  have e : band B w t=top B p w j :=
    Nat.le_antisymm (upperBand (by omega) (by omega)) (lowerBand (by omega))
  rw [s.sees,e]
  omega

theorem Ready.clear {t : Nat} (u : t<tick B p w 0) : ¬struck B d w t := by
  have a := (major B p w 0 s.input).2.1
  rw [←s.first p,←s.ages p 0] at a
  have h := (window (base B w) t).1
  intro v
  have e := (s.sees t).mp v
  unfold band at e
  by_cases m : base B w=level (base B w) t
  · rw [←m] at e;omega
  have f := increasing (show base B w+1<level (base B w) t+1 by omega)
  omega

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan
