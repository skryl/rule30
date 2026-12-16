import Rule30.ForwardLoomBobbinStripePosition

namespace Rule30.ForwardLoom.Bobbin.Stripe
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

def date (j : Nat) := localTime (slot j)+129*distance j
def quiet (x : Row) := ∀t,¬hit (run x t) 0
def rings (x : Row) := ∃t,hit (run x t) 0

variable {j t : Nat} {i : Int} {x : Row}

theorem Event.same (g : Event x j) (l : t≤localTime (slot j)) (u : i≤station j+16) :
    run x t i=run (model j) t i := by
  have a := (geometry (slot j)).2.2.2.2.2.1
  apply light_cone
  intro y _ h
  exact g _ (by omega)

theorem Event.side (g : Event x j) (l : t≤localTime (slot j)) {s : Nat}
    (a : Lower (run (model j) t) (station j) s) :
    Lower (run x t) (station j) s := fun i => (g.same l (by omega)).trans (a i)

theorem Event.before (g : Event x j)
    (h : trace (model j) (station j) (phase (slot j)) (localTime (slot j))) :
    trace x (station j) (phase (slot j)) (localTime (slot j)) := by
  refine ⟨?_,g.side (Nat.le_refl _) h.2⟩
  intro i l
  refine ⟨g.side (by omega) (h.1 i l).1,?_⟩
  rw [hit,g.same (by omega) (by omega),g.same (by omega) (by omega)]
  exact (h.1 i l).2

theorem Event.lock (g : Event x j) (a : j%5≠3) : Off x (station j) := by
  have b : slot j≠3 := fun e => a (congrArg Fin.val e)
  have r := response (slot j)
  rw [if_neg b] at r
  obtain ⟨c,z,h,v⟩ := inspected r (station j)
  apply (g.before c).off
  apply Locked.forever (t:=phase (slot j)+localTime (slot j))
  rw [sleeps,decide_eq_true_eq] at h
  refine ⟨(g.before c).2,z%2^11,h,?_⟩
  intro i l
  rw [g.same (Nat.le_refl _) (by omega),model,v,Canal.upper,Nat.testBit_mod_two_pow,
    decide_eq_true l,Bool.true_and]

theorem Event.silent (g : Event x j) (a : j%5≠3) : quiet x := by
  intro t
  have h := g.lock a (distance j) t
  rwa [station,Int.sub_self] at h

theorem Event.dispatch (g : Event x j) (a : j%5=3) :
    trace x (station j) (phase (slot j)) (localTime (slot j)) ∧
    Pulse (run x (localTime (slot j))) (station j) := by
  have b : slot j=3 := Fin.ext a
  have r := response (slot j)
  rw [if_pos b] at r
  obtain ⟨v,m,p⟩ := signal r (station j)
  refine ⟨g.before v,g.side (Nat.le_refl _) m,?_⟩
  intro i l
  rw [g.same (Nat.le_refl _) (by omega)]
  exact p i l

theorem Event.here (g : Event x j) (a : j%5=3) :
    First x 0 (date j) ∧ Pulse (run x (date j)) 0 := by
  obtain ⟨v,h⟩ := g.dispatch a
  have u := deliver v h (distance j)
  rwa [station,Int.sub_self] at u

theorem dateOf (j : Nat) (h : j%5=3) : date j=7488+11739*(j/5) := by
  have e : slot j=3 := Fin.ext h
  rw [date,distance,e,show index 3=57 by decide,show localTime 3=135 by decide]
  omega

theorem Event.answer (g : Event x j) : rings x ↔ j%5=3 := by
  constructor
  · rintro ⟨t,h⟩
    exact Classical.byContradiction (fun u => g.silent u t h)
  exact fun a => ⟨_,(g.here a).1.1⟩

end Rule30.ForwardLoom.Bobbin.Stripe
