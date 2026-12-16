import Rule30.CompassSirenRepeatPhase

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

def board (p : Target) := Queue.panel (target p).prog

/-- Aligned, nonterminal physical visit. No bit value is prescribed. -/
def Live (p : Target) (w : Word) (m s : Nat) :=
  let a := (target p).prog
  At p w m s ∧ m%4=0 ∧ ∃ u, Queue.Event a.size (Queue.data a).length
    (frame (input p w) s) false u

def ray (p : Target) (m : Nat) := (board p).tap (3*m+4)

def Low (p : Target) (w : Word) (m t : Nat) :=
  run (input p w) t (ray p m+↑t)=false

variable {p : Target} {w : Word} {m s d : Nat}

theorem nonempty (a : Live p w m s) : (after (start p w) m).tape≠[] := by
  obtain ⟨v,_,u,h⟩ := a
  intro g
  rw [(Retry.age v).1,g] at h
  have := ((Queue.last ..).mp h).1
  contradiction

theorem qualify (v : At p w m s) (a : m%4=0)
    (g : (after (start p w) m).tape≠[]) : Live p w m s := by
  refine ⟨v,a,?_⟩
  rw [(Retry.age v).1]
  cases e : (after (start p w) m).tape with
  | nil => contradiction
  | cons b u => exact ⟨_,(Queue.step ..).mpr ⟨rfl,rfl⟩⟩

theorem split (a : Live p w m s) :
    ∃ j b u, after (start p w) m=packet p j (b::u) := by
  obtain ⟨n,g⟩ := Nat.dvd_of_mod_eq_zero a.2.1
  obtain ⟨j,v,l⟩ := blocks p 0 (plain w) n
  have h : after (start p w) m=packet p j v := by rw [g,source,l]
  cases v with
  | nil => exact False.elim (nonempty a (by rw [h];rfl))
  | cons b u => exact ⟨j,b,u,h⟩

theorem read (a : Live p w m s) (r : Ready (board p) (3*m) d) (k : Nat) :
    Low p w m (date p s (3*m) d k) ↔
      Blink (board p) (frame (input p w) s) := by
  obtain ⟨j,b,u,h⟩ := split a
  have z := (Retry.age a.1).1
  rw [h] at z
  have q : run (input p w) (date p s (3*m) d k)
      (ray p m+↑(date p s (3*m) d k))=b.isSome := by
    change frame (input p w) (s+scale p*delay (3*m) d k) (ray p m)=_
    rw [Ruler.add,z]
    exact signal r b (render u) k
  rw [Low,q,board,slot p _ _ (sound (ready p w) a.1).2,h]
  have e : (packet p j (b::u)).phase.val%4=0 := by
    change (Bell.phase (target p) (4*j)).val%4=0
    rw [scaled];omega
  rw [and_iff_right e]
  cases b with
  | none => exact iff_of_true rfl rfl
  | some b => exact iff_of_false (by change ¬true=false;decide) (by change ¬some false=some true;decide)

theorem authentic (a : Live p w m s) (r : Ready (board p) (3*m) d) {k : Nat}
    (b : Low p w m (date p s (3*m) d k)) :
    ∃ i, 4*i<m ∧ p.marked (after (initial p.prog w) i) :=
  previous p w m s a.1 ((read a r k).mp b)

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
