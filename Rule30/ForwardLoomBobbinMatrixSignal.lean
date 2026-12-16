import Rule30.ForwardLoomBobbinMatrixPosition

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

open Stripe (rings quiet)

variable {j t : Nat} {m : Mask} {i : Int} {x : Row}

theorem Event.same (g : Event x j m) (l : t≤time m) (u : i≤station j m+16) :
    run x t i=run (model j m) t i := by
  have a := (geometry m).2.1
  have b := (numbers j m).2
  apply light_cone
  intro y _ h
  exact (g.2 _ (by omega)).trans (aligned j m _ (by omega)).symm

theorem Event.side (g : Event x j m) (l : t≤time m) {s : Nat}
    (a : Lower (run (model j m) t) (station j m) s) :
    Lower (run x t) (station j m) s := fun i => (g.same l (by omega)).trans (a i)

theorem Event.before (g : Event x j m)
    (h : trace (model j m) (station j m) (phase m) (time m)) :
    trace x (station j m) (phase m) (time m) := by
  refine ⟨?_,g.side (Nat.le_refl _) h.2⟩
  intro i l
  refine ⟨g.side (by omega) (h.1 i l).1,?_⟩
  rw [hit,g.same (by omega) (by omega),g.same (by omega) (by omega)]
  exact (h.1 i l).2

theorem Event.lock (g : Event x j m) (a : gate m≠true) : Off x (station j m) := by
  have r := response m g.1
  rw [if_neg a] at r
  obtain ⟨c,z,h,v⟩ := inspected r (station j m)
  apply (g.before c).off
  apply Locked.forever (t:=phase m+time m)
  rw [sleeps,decide_eq_true_eq] at h
  refine ⟨(g.before c).2,z%2^11,h,?_⟩
  intro i l
  rw [g.same (Nat.le_refl _) (by omega),model,v,Canal.upper,Nat.testBit_mod_two_pow,
    decide_eq_true l,Bool.true_and]

theorem Event.silent (g : Event x j m) (a : gate m≠true) : quiet x := by
  intro t
  have h := g.lock a (distance j m) t
  rwa [station,Int.sub_self] at h

theorem Event.dispatch (g : Event x j m) (a : gate m=true) :
    trace x (station j m) (phase m) (time m) ∧
    Pulse (run x (time m)) (station j m) := by
  have r := response m g.1
  rw [if_pos a] at r
  obtain ⟨v,m',p⟩ := signal r (station j m)
  refine ⟨g.before v,g.side (Nat.le_refl _) m',?_⟩
  intro i l
  rw [g.same (Nat.le_refl _) (by omega)]
  exact p i l

theorem Event.here (g : Event x j m) (a : gate m=true) :
    First x 0 (date j m) ∧ Pulse (run x (date j m)) 0 := by
  obtain ⟨v,h⟩ := g.dispatch a
  have u := deliver v h (distance j m)
  rwa [station,Int.sub_self] at u

theorem Event.answer (g : Event x j m) : rings x ↔ gate m=true := by
  constructor
  · rintro ⟨t,h⟩
    exact Classical.byContradiction (fun u => g.silent u t h)
  exact fun a => ⟨_,(g.here a).1.1⟩

theorem Event.when (g : Event x j m) (a : gate m=true) :
    date j m=1677*j+(if m=8 then 1794 else 1729) := by
  have h := (geometry m).2.2.2 a g.1
  unfold date distance
  omega

end Rule30.ForwardLoom.Bobbin.Matrix
