import Rule30.CompassTridentSeek

/-!
The second part of a flight saves one clear bit. The endpoint is
included only on the left selection. The first part uses no cell tests.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open Ruler (frame)
open ForwardLocal (offset)

def updateBit (l : Bool) (x : Row) (ok : Bool) := ok && !x (offset l)

def finish (l : Bool) (x : Row) (ok : Bool) := ok && !(l && x (-1))

inductive Final (e l : Bool) : Row → Bank → Bool → Nat → Row → Bank → Bool → Prop
  | hit {v : Bank} {x ok} : v.y=0 → Final e l x v ok 0 x (rotate e v) (finish l x ok)
  | next {v : Bank} {x ok n y w t} : v.y≠0 →
      Final e l (frame x 1) (land e v) (updateBit l x ok) n y w t →
        Final e l x v ok (n+1) y w t

inductive Flight (e l : Bool) : Row → Bank → Nat → Row → Bank → Bool → Prop
  | openWindow {v : Bank} {x n y w t} : v.x=0 →
      Final e l x (arm v) true n y w t → Flight e l x v n y w t
  | next {v : Bank} {x n y w t} : v.x≠0 →
      Flight e l (frame x 1) (approach e v) n y w t → Flight e l x v (n+1) y w t

variable {x y y' : Row} {e l ok t t' : Bool} {z v v' : Bank} {m n : Nat}

theorem Final.unique (a : Final e l x z ok m y v t)
    (b : Final e l x z ok n y' v' t') : m=n ∧ y=y' ∧ v=v' ∧ t=t' := by
  induction a generalizing n y' v' t' with
  | hit a =>
    cases b with
    | hit => exact ⟨rfl,rfl,rfl,rfl⟩
    | next u _ => exact False.elim (u a)
  | next f _ ih =>
    cases b with
    | hit u => exact False.elim (f u)
    | next _ b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem Flight.unique (a : Flight e l x z m y v t)
    (b : Flight e l x z n y' v' t') : m=n ∧ y=y' ∧ v=v' ∧ t=t' := by
  induction a generalizing n y' v' t' with
  | openWindow a g =>
    cases b with
    | openWindow _ h => exact g.unique h
    | next u _ => exact False.elim (u a)
  | next f _ ih =>
    cases b with
    | openWindow u _ => exact False.elim (f u)
    | next _ b =>
      obtain ⟨rfl,rfl,rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl,rfl,rfl⟩

theorem startApproach (s : Trestle.Bank) (b e : Bool) :
    approach e (startAt s b)=startAt (Trestle.east e s) b := by
  cases b <;> simp [approach,startAt,Trestle.east] <;> omega

theorem ready (s : Trestle.Bank) (b : Bool) (a : s.inwards=s.hand) :
    arm (startAt s b)=closeAt s := by
  cases b <;> simp [arm,startAt,closeAt,a] <;> omega

theorem descend (s : Trestle.Bank) (e : Bool) :
    land e (closeAt s)=closeAt (Trestle.east e s) := by
  cases e <;> simp [land,closeAt,Trestle.east] <;> omega

theorem exchange (s : Trestle.Bank) (e : Bool) (a : s.inwards=0) :
    rotate e (closeAt s)=pack (Trestle.turn e s) := by
  simp [rotate,closeAt,pack,startAt,Trestle.turn,a]


variable {s u : Trestle.Bank}

theorem transferFinal (h : Stable s) (r : s.inwards≤s.hand)
    (g : Trestle.Flight e l x s ok m y u t) :
    Fresh u ∧ Final e l x (closeAt s) (decide (s.inwards=s.hand) || ok) m y (pack u) t := by
  induction g with
  | @hit s x ok a =>
    refine ⟨h.turn a e,?_⟩
    rw [←exchange s e a]
    exact .hit a
  | @move s x ok n y u t a g ih =>
    have p : (Trestle.east e s).inwards≤(Trestle.east e s).hand := by
      simp only [Trestle.east];omega
    obtain ⟨j,k⟩ := ih (h.east a e) p
    refine ⟨j,.next a ?_⟩
    rw [descend]
    have v : (Trestle.east e s).inwards≠(Trestle.east e s).hand := by
      simp only [Trestle.east];omega
    rw [decide_eq_false v,Bool.false_or] at k
    exact k

theorem transferFlight (h : Stable s) (r : s.hand≤s.inwards)
    (g : Trestle.Flight e l x s ok m y u t) (b : Bool) :
    Fresh u ∧ Flight e l x (startAt s b) m y (pack u) t := by
  induction g with
  | @hit s x ok a =>
    have q : s.inwards=s.hand := by have := h.2.1;omega
    obtain ⟨j,k⟩ := transferFinal h (by omega) (Trestle.Flight.hit
      (e:=e) (l:=l) (x:=x) (ok:=ok) a)
    refine ⟨j,.openWindow (by simp [startAt,q]) ?_⟩
    rw [ready s b q]
    rwa [decide_eq_true q,Bool.true_or] at k
  | @move s x ok n y u t a g ih =>
    by_cases q : s.inwards=s.hand
    · obtain ⟨j,k⟩ := transferFinal h (by omega) (Trestle.Flight.move a g)
      refine ⟨j,.openWindow (by simp [startAt,q]) ?_⟩
      rw [ready s b q]
      rwa [decide_eq_true q,Bool.true_or] at k
    have p : (Trestle.east e s).hand≤(Trestle.east e s).inwards := by
      simp only [Trestle.east];omega
    obtain ⟨j,k⟩ := ih (h.east a e) p
    exact ⟨j,.next (by simp only [startAt];omega) (by rw [startApproach];exact k)⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
