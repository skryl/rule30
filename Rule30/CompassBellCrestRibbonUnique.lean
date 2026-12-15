import Rule30.CompassBellCrestRibbonResolve

/-!
The passive relation is single-valued. A live physical row determines
the input and elapsed time, and a command row determines one full
source configuration. Unbounded position information can be used
to establish this relation. It is absent from the alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
open Pulse (Word)
open Relay (Before stamp literal ordered)
open Queue.Flare
open Queue.Flare.Relay (program target atStep)

variable {x : Row} {w v : Word} {t u : Nat}

theorem copied (e : size w=size v) (h : board w=board v) : w=v := by
  have u : w.length=v.length := by unfold size at e;omega
  have g : record w=record v := by rw [record,record,e]
  refine List.ext_getElem u ?_
  intro k l m
  rw [←original w k l,←original v k m,h,g]

theorem uniqueRow (a : Live w t) (b : Live v u) (h : run (board w) t=run (board v) u) :
    w=v ∧ t=u := by
  have q := resolved a b h
  exact ⟨copied q.1 q.2.2,q.2.1⟩

theorem current (e : Before w t) : Live w (stamp t) := by
  intro j l
  have q := clearUntil e j l
  rwa [literal,encoded] at q

theorem uniqueCommand (e : Before w t) (f : Before v u)
    (h : scene w t=scene v u) : w=v ∧ t=u := by
  rw [scene,scene,encoded,encoded] at h
  obtain ⟨q,g⟩ := uniqueRow (current e) (current f) h
  refine ⟨q,?_⟩
  rcases Nat.lt_trichotomy t u with l|l|l
  · exact False.elim ((Nat.ne_of_lt (ordered l)) g)
  · exact l
  exact False.elim ((Nat.ne_of_lt (ordered l)) g.symm)

theorem functional {s r : CTS.Config program} (a : sim.Rel s x) (b : sim.Rel r x) : s=r := by
  obtain ⟨w,t,h,rfl,u⟩ := a
  obtain ⟨v,j,g,rfl,p⟩ := b
  obtain ⟨rfl,rfl⟩ := uniqueCommand h g (u.symm.trans p)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Ribbon
