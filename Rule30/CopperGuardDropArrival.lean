import Rule30.CopperGuardDropOpen

/-!
The previous copy actually couples to its western neighbor.
An explicit comparison at that emitting tick sees the difference
travel west, then disappear on that fastest route behind a high.
The timing guarantee applies to all possible eastern payloads.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Watched (alarm)

def row (n s : Nat) := run (initialRow n false) s
def changed (n i s : Nat) := Copper.flip (row n s) (emitter n i s)
def Whole (n s : Nat) (y : Row) :=
  ∀ t, s+t≤123*T n → ∀ u≤(41:Int), run (row n s) t u=run y t u

variable {n i s : Nat}

theorem same {y : Row} (h : i≤count n) (l : s≤T n)
    (e : WestEqual (row n s) y (emitter n i s)) : Whole n s y := by
  intro t a j b
  rw [row,←run_add]
  exact closed (large n) (lowSide n) l (window n i s h l).1 e t a j b

theorem strictlyBefore (n : Nat) : 123*T n<(socket n).due := by
  rw [Socket.due,links,T];omega

theorem dark {y : Row} (a : Whole n s y) (t : Nat) (h : s+t≤123*T n) :
    ¬alarm.fires (run y t) := by
  intro z
  have g := (Queue.Tower.Sentry.Canal.atZero _).mp z
  rw [hit,Int.zero_add,←a t h 0 (by decide),←a t h 1 (by decide),row,←run_add] at g
  exact GuardRetry.silent n false (s+t) (Nat.lt_of_le_of_lt h (strictlyBefore n))
    ((Queue.Tower.Sentry.Canal.atZero _).mpr g)

theorem west (n i s : Nat) : WestEqual (row n s) (changed n i s) (emitter n i s) := by
  intro j l
  rw [changed,Copper.flip,if_neg (by omega)]

theorem transferred (a : Open n i s) :
    Arrives (row n s) (changed n i s) (emitter n i s) 1 := by
  apply (pass (west n i s) 0).mpr
  exact ⟨by simp [Arrives,changed,run,Copper.flip],by
    rw [run,Int.natCast_zero,Int.sub_zero];exact a⟩

def Lost (n i s : Nat) :=
  let u := emitter n i s
  s+u.toNat≤44*T n ∧
  ∃ r, 1≤r ∧ r+41<u.toNat ∧ Cut (row n s) (changed n i s) u r

theorem loss (h : i≤count n) (l : s≤T n) (a : Open n i s) : Lost n i s := by
  let u := emitter n i s
  have w := window n i s h l
  have z : 42≤u.toNat := w.2.2
  have v : s+u.toNat≤44*T n := w.2.1
  have g : ¬Arrives (row n s) (changed n i s) u (u.toNat-41) := by
    intro b
    exact b (same h l (west n i s) _ (by omega) _ (by omega))
  obtain ⟨r,d,e,f⟩ := lost (west n i s) (transferred a) _ g
  exact ⟨v,r,d,by unfold u at *;omega,f⟩

theorem retained (h : Window n i s) :
    Rightmost (run (changed n i (tick n false i)) (s-tick n false i))
      (row n s) (emitter n i s) := by
  have g : Rightmost (changed n i (tick n false i)) (row n (tick n false i))
      (emitter n i (tick n false i)) := by
    refine ⟨by simp [changed,Copper.flip],?_⟩
    intro j l
    rw [changed,Copper.flip,if_neg (by omega)]
  have r := g.after (s-tick n false i)
  rw [row,←run_add,Nat.add_sub_of_le h.1,
    show emitter n i (tick n false i)+↑(s-tick n false i:Nat)=emitter n i s
      by have := h.1;unfold emitter;omega] at r
  exact r

end Rule30.Copper.GuardDrop
