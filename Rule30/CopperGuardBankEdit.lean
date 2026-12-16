import Rule30.CopperGuardBankEncoding

/-!
Diagnostic intervention only. Flipping the physical head on the
shared date reverses the positive and negative reports for every
address. Earlier ticks are left unchanged.
-/
namespace Rule30.Copper.GuardBank
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CopperGuard.Two (hitAt)
open Watched (alarm)

def edited (t x : Word) (i : Nat) :=
  let z := (encoding t).row (input x)
  if i<tick t then run z i else run (Copper.flip (run z (tick t)) (origin t)) (i-tick t)

theorem panel (t x : Word) : Coupler.Panel (edit t x) (port t (input x)) := by
  apply (mounted t (input x)).1.free
  intro i h
  rw [edit,Copper.flip,if_neg (by omega)]

variable {t x y : Word} {b : Bool} (e : t=x++b::y)
include e

theorem inverted : edit t x (port t (input x)+31)=(!b) := by
  rw [edit,Copper.flip,if_pos rfl,contact e]

theorem changed :
    Copper.flip (run ((encoding t).row (input x)) (tick t)) (origin t)=
      Copper.place (edit t x) (station t (input x)) := by
  funext i
  rw [row e,start,Copper.flip,Copper.translate,Copper.place,edit,Copper.flip,←place]
  split <;> split <;> first | rfl | omega

theorem early (i : Nat) (a : i<tick t) : ¬alarm.fires (edited t x i) := by
  simp only [edited,if_pos a,row e]
  cases b
  · exact (firstReport e).2 _ (by unfold due;omega)
  exact never e i

theorem late (i : Nat) (a : tick t≤i) :
    alarm.fires (edited t x i) ↔ Queue.Tower.Sentry.Canal.hit
      (run (edit t x) (i-tick t)) (station t (input x)) := by
  simp only [edited,if_neg (Nat.not_lt.mpr a),changed e]
  exact hitAt ..

omit e

theorem veto (h : t=x++false::y) (i : Nat) : ¬alarm.fires (edited t x i) := by
  by_cases a : i<tick t
  · exact early h _ a
  rw [late h _ (by omega)]
  exact ((panel t x).block (inverted h)).1 (links t) _

theorem ignite (h : t=x++true::y) :
    alarm.fires (edited t x (due t)) ∧ ∀ i<due t, ¬alarm.fires (edited t x i) := by
  have g := ((panel t x).send (inverted h) (links t)).1
  constructor
  · rw [late h _ (by unfold due;omega),due,Nat.add_sub_cancel_left]
    exact g.1
  intro i l
  by_cases a : i<tick t
  · exact early h _ a
  rw [late h _ (by omega)]
  exact g.2 _ (by unfold due at l;omega)

end Rule30.Copper.GuardBank
