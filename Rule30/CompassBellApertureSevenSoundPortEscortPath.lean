import Rule30.CompassBellApertureSevenSoundPortEscortSolo

/-!
At real openings every earlier packet misses even the first
guarded delivery. The one terminal flag passes. Every later
train actually delivers a packet and fails the second test.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
open Rotor.Front.Pair.Compass
open Tide (address command crest pivot spot)
open Tide.Source (render)
open Pulse (Word)
open Queue.Fast (Clock)

variable {p : Plan.Target} {w : Word} {i j n : Nat} {c : Clock}

abbrev installed (p : Plan.Target) (w : Word) (c : Clock) := Tide.Source.Installed p w c
abbrev age (p : Plan.Target) (w : Word) (j : Nat) := Tide.Source.age p w (Tide.command j)

def Report (c : Clock) (r : List Nat) (j n : Nat) :=
  Chorus.Ticket c r (Tide.command j) n ∧ Ring (run c.x (c.P*n)) (spot c j n)

theorem launchAt (g : installed p w c) (r : ticket p w c j n) :
    c.E+n=Queue.launch (address j) (tape p w j) ∧ n=age p w j ∧ tape p w j≠[] :=
  let f := r.age g.loaded g.starts
  ⟨f.2.1,(r.1.age g.loaded g.starts).2,f.2.2⟩

theorem earlier (g : installed p w c) (a : Calibrated c j)
    (r : ticket p w c j n) (h : Heard (run c.x (c.P*n)) (spot c j n)) :
    Tide.Source.Active p w j := by
  obtain ⟨e,_,d⟩ := launchAt g r
  change (tape p w j).head?=some true
  cases u : tape p w j with
  | nil => exact False.elim (d u)
  | cons b v =>
    cases b
    · rw [u] at e
      exact False.elim (noTurn a e h)
    rfl

theorem marked (g : installed p w c) (a : Calibrated c j)
    (r : Report c (Tide.Source.rules p w) j n) :
    ∃k,p.prog.size+k<j ∧ p.marked (Tide.Source.original p w k) := by
  have f := earlier g a r.1 r.2.1
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt fun u=>Tide.Source.idle p w u f)
  obtain ⟨k,d,z⟩ := Tide.Source.prior p w m f
  exact ⟨k,by omega,z⟩

theorem Solo.openings (f : Solo p w i) (g : installed p w c) (j : Nat) :
    ticket p w c j (age p w j) := g.atTime (f.live j)

theorem Solo.early (f : Solo p w i) (g : installed p w c) (a : Calibrated c j)
    (l : j<index p i) (r : ticket p w c j n) :
    ¬Heard (run c.x (c.P*n)) (spot c j n) :=
  fun h=>f.first l (earlier g a r h)

theorem Solo.arrival (f : Solo p w i) (g : installed p w c) (a : Equipped c (index p i)) :
    let j := index p i
    let m := age p w j
    let y := run c.x (c.P*m)
    let q := spot c j m
    Report c (Tide.Source.rules p w) j m ∧ Strip y q ∧ Decision y q (duration c j+1) true := by
  have r := f.openings g (index p i)
  have e := (launchAt g r).1
  rw [f.sole] at e
  have u := a.single e
  exact ⟨⟨r,u.read.mpr rfl⟩,(a.fixed.live e).1,u⟩

theorem Solo.returning (f : Solo p w i) (g : installed p w c) (a : Equipped c j)
    (l : index p i<j) (r : ticket p w c j n) :
    Strip (run c.x (c.P*n)) (spot c j n) ∧
    Decision (run c.x (c.P*n)) (spot c j n) (duration c j) false := by
  obtain ⟨v,t⟩ := f.longer l
  have e := (launchAt g r).1
  rw [t] at e
  exact a.repeat e

theorem Solo.exact (f : Solo p w i) (g : installed p w c) (a : Equipped c j) :
    Report c (Tide.Source.rules p w) j n ↔ j=index p i ∧ n=age p w j := by
  constructor
  · intro h
    refine ⟨?_,(launchAt g h.1).2.1⟩
    rcases Nat.lt_trichotomy j (index p i) with l|e|l
    · exact False.elim (f.early g a.fixed l h.1 h.2.1)
    · exact e
    have d := (f.returning g a l h.1).2
    exact False.elim (Bool.false_ne_true (d.read.mp h.2))
  rintro ⟨rfl,rfl⟩
  exact (f.arrival g a).1

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
