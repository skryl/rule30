import Rule30.CompassSentinelMove

/-!
The encoded source runs forever, including after a silent
empty source. It visits its marked phase on a one exactly when
the original source does.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Sentinel

open Pulse (Word)
open Plan (Target)
open Seal (state consume)
open CTS (Config next initial)

def Endless (p : Target) (c : Config p.prog) :=
  ∀ n, (iterateSource next c n).tape≠[]

variable {p : Target} {c : Config p.prog} {x : Config (target p).prog}

theorem live (h : Related p c x) : Endless (target p) x := by
  intro n
  induction n using Nat.strongRecOn generalizing x c with
  | ind n ih =>
    obtain ⟨k,pos,e,a,_⟩ := move p h
    by_cases f : n<k
    · exact a _ f
    rw [←Nat.add_sub_of_le (Nat.le_of_not_gt f),plus]
    exact ih _ (by omega) e

theorem complete (h : Related p c x) : Halts next p.marked c →
    Halts next (target p).marked x := by
  rintro ⟨n,hit⟩
  induction n generalizing x c with
  | zero =>
    obtain ⟨_,_,_,_,e⟩ := move p h
    obtain ⟨k,_,g⟩ := e.mpr hit
    exact ⟨k,g⟩
  | succ n ih =>
    obtain ⟨k,_,e,_,_⟩ := move p h
    obtain ⟨t,g⟩ := ih e hit
    exact ⟨k+t,by rw [plus];exact g⟩

theorem sound (h : Related p c x) : Halts next (target p).marked x →
    Halts next p.marked c := by
  rintro ⟨n,hit⟩
  induction n using Nat.strongRecOn generalizing x c with
  | ind n ih =>
    obtain ⟨k,pos,e,_,a⟩ := move p h
    by_cases f : n<k
    · exact ⟨0,a.mp ⟨n,f,hit⟩⟩
    rw [←Nat.add_sub_of_le (Nat.le_of_not_gt f),plus] at hit
    obtain ⟨t,g⟩ := ih _ (by omega) e hit
    exact ⟨t+1,g⟩

variable (p : Target) (w : Word)

theorem start : Related p (initial p.prog w) (initial (target p).prog (load p w)) := by
  rw [Seal.begin,Seal.begin]
  exact ⟨0,w,[],by simp,by simp [load,encode]⟩

theorem endless : Endless (target p) (initial (target p).prog (load p w)) :=
  live (start p w)

theorem reaches :
    Halts next p.marked (initial p.prog w) ↔
    Halts next (target p).marked (initial (target p).prog (load p w)) :=
  ⟨complete (start ..),sound (start ..)⟩

end Rule30.Rotor.Front.Pair.Compass.Sentinel
