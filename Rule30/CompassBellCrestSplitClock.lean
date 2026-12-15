import Rule30.CompassBellCrestSplitSignal

/-!
The launch arrives at A, the rail closes at B. Before the two
meet, the leftmost two receiver cells are functions of ordinary
time alone. After a silent closure these cells are 01 forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
open Watched (alarm)
open Watched.Control.Seven (wall clock)
open Watched.Control.Seven.Edge

variable {x : Row} {t a b : Nat}

theorem centerWindow (g : Stable x) (p : ∀ i<t,¬alarm.fires (run x i)) (l : t<b) :
    run (window 0 b x) t 0=clock t := by
  obtain ⟨k,rfl⟩ : ∃ k,b=t+(k+1) := ⟨b-t-1,by omega⟩
  rw [(follows g p (k+1)).1,window,if_pos (by decide),schedule]
  rfl

theorem locked (g : Stable x) (p : ∀ i<b,¬alarm.fires (run x i)) (l : b≤t) :
    Closed (run (window 0 b x) t) := by
  have e := (follows g p 0).1
  rw [Nat.add_zero] at e
  rw [show t=b+(t-b) by omega,run_add,e]
  generalize t-b=j
  induction j with
  | zero => exact already _ _
  | succ j ih => exact ih.next

theorem controls (g : Stable x) (p : ∀ i<t,¬alarm.fires (run x i)) (l : t+1<b) :
    run (window 0 b x) t (-1)=wall t (-1) := by
  obtain ⟨k,rfl⟩ : ∃ k,b=t+(k+2) := ⟨b-t-2,by omega⟩
  rw [(follows g (d:=t) p (k+2)).1,
    window,if_pos (by decide),show (- -1:Int).toNat=1 from rfl,
    schedule,Watched.Control.shove,Watched.Control.pairs,schedule]
  have z (t : Nat) : localRule (clock (t+1)) (clock t) false=wall t (-1) := by
    rw [clock,clock,wall,show ((-1:Int)%15).toNat=14 by decide,
      show (t+1)%7=(t%7+1)%7 by omega]
    exact (show ∀ i : Fin 7,
      localRule (decide ((i.val+1)%7≠0)) (decide (i.val≠0)) false=
        (Watched.Control.Seven.trace 14).testBit i.val by decide) ⟨t%7,by omega⟩
  exact z _

theorem closed (h m n t : Nat) (l : n≤m) (e : deadline h n≤t) :
    Closed (run (board h m n) t) :=
  locked (opening h m) (fun i g => (arrival h m).2 _ (by unfold deadline distance at *;omega)) e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split
