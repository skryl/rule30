import Rule30.CopperGuardDropCode

/-!
Even simultaneous comparisons are possible. Until the prescribed
contact one may replace arbitrary eastern cells at every tick in
a diagnostic copy. The detector and all sites through 41 retain
the exact ordinary trace through at least 123 contact times.
There is no claim that such edits preserve the later delivery.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Watched (alarm)

def edge (n : Nat) := top (T n)-↑(T n)

structure Noise (n : Nat) (y : Nat → Row) : Prop where
  original : WestEqual (initialRow n false) (y 0) (edge n)
  steps : ∀ t<T n, WestEqual (step (y t)) (y (t+1)) (edge n)
  ordinary : ∀ s, y (T n+s)=run (y (T n)) s

variable {n : Nat} {y : Nat → Row}

theorem cleanTo (z : Noise n y) (t : Nat) (l : t≤T n) :
    WestEqual (row n t) (y t) (edge n-↑t) := by
  induction t with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero]
    exact z.original
  | succ t ih =>
    intro i a
    have h := ih (by omega)
    rw [←z.steps t l i (by omega),row,run,step,step,←h _ (by omega),←h _ (by omega),←h _ (by omega)]
    rfl

theorem protectedTo (z : Noise n y) (t : Nat) (l : t≤123*T n) (i : Int) (a : i≤41) :
    row n t i=y t i := by
  have g := large n
  by_cases e : t≤T n
  · exact cleanTo z t e i (by unfold edge top;omega)
  have f : Lower (row n (T n)) (flank (T n)) 11 :=
    (Coupler.downstream (lowSide n) (backs (T n))).phase (by unfold backs;omega)
  have p : Lower (y (T n)) (flank (T n)) 11 := by
    intro j
    rw [←cleanTo z _ (Nat.le_refl _) _ (by have := away (T n);unfold edge;omega),f]
  have d : t-T n≤122*T n := by omega
  have u := wall g f _ d (41-i).toNat
  have v := wall g p _ d (41-i).toNat
  have h : (41:Int)-↑(41-i).toNat=i := by omega
  rw [h,row,←run_add,Nat.add_sub_of_le (by omega)] at u
  rw [h,←z.ordinary,Nat.add_sub_of_le (by omega)] at v
  exact u.trans v.symm

theorem noEarly (z : Noise n y) (t : Nat) (l : t≤123*T n) : ¬alarm.fires (y t) := by
  rw [Queue.Tower.Sentry.Canal.atZero,hit,Int.zero_add,
    ←protectedTo z t l 0 (by decide),←protectedTo z t l 1 (by decide)]
  exact fun e => GuardRetry.silent n false t (Nat.lt_of_le_of_lt l (strictlyBefore n))
      ((Queue.Tower.Sentry.Canal.atZero _).mpr e)

end Rule30.Copper.GuardDrop
