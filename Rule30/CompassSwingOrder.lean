import Rule30.CompassSwingWatch

/-!
Reports have strictly increasing physical times. The cell
at the reporting tick is an actual bit of the unmodified
ordinary Rule 30 evolution.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Swing
open ForwardTandem (Film)
open ForwardSlice (Device device)
open Plan (Target)
open Siren (target input)
open Pulse (Word)

variable {p : Target} {w : Word} {x y : State} {m n s t : Nat} {i r : Int}
variable {L : Film} {d : Device}

theorem Signal.unique (a : Signal L d x s i) (b : Signal L d x t r) : s=t ∧ i=r := by
  obtain ⟨u,v,z,k,_,h,q,rfl,_⟩ := a
  obtain ⟨u',v',z',k',_,h',q',rfl,_⟩ := b
  obtain ⟨e,rfl⟩ := k.unique k'
  obtain rfl := Option.some.inj e
  obtain rfl := h.unique h'
  exact ⟨q.unique q',rfl⟩

theorem Signal.later (a : Signal L d x s i) (e : x.point.ray< -2) : x.point.time<s := by
  obtain ⟨_,_,_,k,_,h,q,_⟩ := a
  have := k.forward e
  have := Swing.later h (by omega)
  have := q.forward
  omega

theorem Hit.unique (h : Hit p w m s i) (g : Hit p w m t r) : s=t ∧ i=r := by
  obtain ⟨x,a,b⟩ := (seen ..).mp h
  obtain ⟨y,d,e⟩ := (seen ..).mp g
  obtain rfl := a.unique d
  exact b.unique e

theorem Hit.physical (h : Hit p w m s i) :
    m<s ∧ run (input p w) (Queue.budget (width p) s) (i+↑(Queue.budget (width p) s))=false := by
  obtain ⟨x,a,b⟩ := (seen ..).mp h
  have z := sound a
  refine ⟨Nat.lt_trans z.1 (b.later z.2.edge),?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,u⟩ := b
  exact u

theorem before (h : Prefix (film p w) (device (target p).prog) m x)
    (a : Signal (film p w) (device (target p).prog) x s i)
    (g : Prefix (film p w) (device (target p).prog) n y) (e : m<n) : s<y.point.time := by
  induction g with
  | begin => omega
  | @more k u v f b g ih =>
    by_cases z : m=k
    · subst k
      obtain rfl := h.unique b
      rw [g.low a] at g
      obtain ⟨_,_,c,_,l⟩ := g.hear (sound h).2.edge
      rwa [(a.unique c).1]
    exact Nat.lt_trans (ih (by omega)) (g.forward (sound b).2.edge)

theorem Hit.earlier (h : Hit p w m s i) (g : Hit p w n t r) (e : m<n) : s<t := by
  obtain ⟨x,a,b⟩ := (seen ..).mp h
  obtain ⟨y,d,c⟩ := (seen ..).mp g
  exact Nat.lt_trans (before a b d e) (c.later (sound d).2.edge)

end Rule30.Rotor.Front.Pair.Compass.Swing
