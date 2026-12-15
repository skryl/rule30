import Rule30.CompassSwingCommand

/-!
A report is a finite prefix of the chronological walk ending
on the low sample itself. There is no given turn time or number
of commands. The indices in Prefix and Report label executions.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film Find load)
open ForwardSlice (Device device)
open Queue.Echo (rows)
open CTS (initial next)
open Plan (Target)
open Siren (target Output flag input after)
open Pulse (Word)

inductive Prefix (L : Film) (d : Device) : Nat → State → Prop
  | begin {r} : Find (L 1) (-3) r → Prefix L d 0 ⟨⟨1,r⟩,0⟩
  | more {m x y lit} : Prefix L d m x → Step L d x lit y → Prefix L d (m+1) y

def Report (size d : Nat) (x : Row) (m t : Nat) (r : Int) :=
  let L := rows d x
  let q := load size d x
  ∃ z, Prefix L q m z ∧ Signal L q z t r

def Alarm (size d : Nat) (x : Row) := ∃ m t r, Report size d x m t r

def width (p : Target) := (Queue.data (target p).prog).length
def film (p : Target) (w : Word) := rows (width p) (input p w)
def Hit (p : Target) (w : Word) := Report (target p).prog.size (width p) (input p w)

variable {p : Target} {w : Word} {x y : State} {m t : Nat} {r : Int}
variable {L : Film} {d : Device}

theorem Prefix.unique (h : Prefix L d m x) (k : Prefix L d m y) : x=y := by
  induction h generalizing y with
  | begin g =>
    cases k with
    | begin f => rw [g.unique f]
  | more _ g ih =>
    cases k with
    | more f z =>
      obtain rfl := ih f
      exact (g.unique z).2

theorem entry (p : Target) (w : Word) :
    ∃ x, Prefix (film p w) (device (target p).prog) 0 x ∧
      Tracks p (film p w) x (Siren.start p w) ∧ x.point.time=1 := by
  obtain ⟨a,_,⟨v,f,_⟩,b⟩ := ForwardTandem.begin (target p).prog (Siren.encode w)
  refine ⟨⟨a,0⟩,?_,⟨rfl,0,?_,b.front⟩,v⟩
  · cases a
    dsimp only at v
    subst v
    exact .begin f
  apply Fin.ext
  simp [Siren.start,initial,Queue.phase]

theorem sound (h : Prefix (film p w) (device (target p).prog) m x) :
    m<x.point.time ∧ Tracks p (film p w) x (after (Siren.start p w) m) := by
  induction h with
  | begin g =>
    obtain ⟨_,s,a,_⟩ := entry p w
    obtain rfl := s.unique (.begin g)
    exact ⟨by simp,a⟩
  | more _ g ih =>
    have z := g.forward ih.2.edge
    rw [Siren.add]
    exact ⟨by omega,(ih.2.advance g).1⟩

theorem complete (h : (after (Siren.start p w) m).tape≠[]) :
    ∃ x, Prefix (film p w) (device (target p).prog) m x := by
  induction m with
  | zero =>
    obtain ⟨x,s,_⟩ := entry p w
    exact ⟨x,s⟩
  | succ m ih =>
    have e : (after (Siren.start p w) m).tape≠[] := by
      intro a
      rw [Siren.add,Siren.freeze a] at h
      contradiction
    obtain ⟨x,s⟩ := ih e
    obtain ⟨_,y,g,_⟩ := (sound s).2.command e
    exact ⟨y,.more s g⟩

theorem seen (p : Target) (w : Word) (m t : Nat) (r : Int) :
    Hit p w m t r ↔ ∃ x, Prefix (film p w) (device (target p).prog) m x ∧
      Signal (film p w) (device (target p).prog) x t r := by
  have e : load (target p).prog.size (width p) (input p w)=device (target p).prog :=
    ForwardTandem.loaded (target p).prog (Siren.encode w)
  simp only [Hit,Report,e,film]

theorem exactly (p : Target) (w : Word) (m : Nat) :
    (∃ t r, Hit p w m t r) ↔ Output p (after (Siren.start p w) m)=flag := by
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨x,g,k⟩ := (seen ..).mp h
    exact (sound g).2.signal.mp ⟨_,_,k⟩
  intro h
  have live : (after (Siren.start p w) m).tape≠[] := by
    intro e
    rw [Output,e] at h
    contradiction
  obtain ⟨x,g⟩ := complete live
  obtain ⟨t,r,k⟩ := (sound g).2.signal.mpr h
  exact ⟨t,r,(seen ..).mpr ⟨x,g,k⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Swing
