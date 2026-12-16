import Rule30.CopperGuardDropGap

/-!
The successful contact's causal influence must traverse each
earlier blocking site. It does so strictly after even its own
speed-one arrival there. These comparisons use a single flip
at the selected contact, preserving the entire preceding history.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Queue.Tower.Sentry.Canal (atZero)
open Watched (alarm)

variable {x y : Row} {p u : Int} {t : Nat}

theorem sealed (g : WestEqual x y p) (h : ∀ j<t, run x j p=run y j p) :
    WestEqual (run x t) (run y t) p := by
  induction t with
  | zero => exact g
  | succ t ih =>
    have e := ih (fun j l => h j (by omega))
    have b (i : Int) (l : i≤p) : run x t i=run y t i := by
      by_cases z : i=p
      · rw [z];exact h _ (by omega)
      exact e _ (by omega)
    intro i l
    rw [run,run,step,step,b _ (by omega),b _ (by omega),b _ (by omega)]

theorem transit (g : WestEqual x y u) (a : Cut x y u 8) (l : 1<p) (k : p+8<u)
    (v : alarm.fires (run x t)) (w : ¬alarm.fires (run y t)) :
    ∃ j<t, u-p<↑j ∧ run x j p≠run y j p := by
  apply Classical.byContradiction
  intro none
  have f (j : Nat) (b : j<t) : run x j p=run y j p := by
    by_cases r : 8<j
    · by_cases e : u-p<↑j
      · exact Classical.byContradiction fun d => none ⟨j,b,e,d⟩
      exact a.2.2.2 _ r p (by omega)
    exact preceding g j p (by omega)
  have z := sealed (x:=x) (y:=y) (p:=p) (fun i h => g _ (by omega)) f
  apply w
  rw [atZero,hit,Int.zero_add,←z 0 (by omega),←z 1 (by omega)]
  exact (atZero _).mp v

variable (n : Nat)
def trip (n : Nat) := 72+129*(socket n).links

theorem scattered (p : Int) (l : 1<p) (k : p+8<(socket n).origin) :
    ∃ j<trip n, (socket n).origin-p<↑j ∧
      run (initialRow n false) (T n+j) p≠GuardRetry.edited n false (T n+j) p := by
  let x := row n (T n)
  let y := Copper.flip x (socket n).origin
  have e : WestEqual x y (socket n).origin := by
    intro i h
    rw [show y=Copper.flip x (socket n).origin from rfl,Copper.flip,if_neg (by omega)]
  have f (j : Nat) : GuardRetry.edited n false (T n+j)=run y j := by
    rw [GuardRetry.edited]
    rw [if_neg (by unfold T;omega),T,Nat.add_sub_cancel_left];rfl
  have z (j : Nat) : run (initialRow n false) (T n+j)=run x j := run_add ..
  obtain ⟨a,b,c⟩ := slower n
  change alarm.fires (run (initialRow n false) (T n+trip n)) at b
  change ¬alarm.fires (GuardRetry.edited n false (T n+trip n)) at c
  rw [z] at b
  rw [f] at c
  obtain ⟨j,h,r,d⟩ := transit e a l k b c
  exact ⟨j,h,r,by rw [z,f];exact d⟩

end Rule30.Copper.GuardDrop
