import Rule30.CouplerSurgeResult
import Rule30.CopperGuardKnock

/-! Two stationary sites recognize the contact after any arming
time in the quiet part of the flight. The first rise on the right
is the local clock. Neither parity nor flight distance is needed. -/
namespace Rule30.Coupler.Surge
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (machine)
open Rotor.Front.Pair.Compass
open Queue (Panel panel launch)
open Queue.Flare.Focus.Path (elapsed reaches)
open Weave.QueueRun (seed)
open Return (prog atStep)
open Beacon (Fires tap)
open HeadContact (Clear)
set_option maxHeartbeats 320000
set_option maxRecDepth 6200
set_option Elab.async false

variable {P u : Word} {j : Nat} {b : Bool}

open CopperGuard (Knock FirstRight)
def ClearFor (x : Row) (s : Int) (d : Nat) :=
  (∀i,i<d → run x i s=false) ∧ FirstRight x s (d-1)

theorem verdict {x : Row} {s : Int} {d a : Nat} (l : a<d) (q : ClearFor x s d) :
    Knock (run x a) s ↔ Hit x s d := by
  have e : FirstRight (run x a) s (d-1-a) := by
    constructor
    · rw [←run_add,Nat.add_sub_of_le (by omega)];exact q.2.1
    intro i t
    rw [←run_add]
    exact q.2.2 _ (by omega)
  constructor
  · rintro ⟨t,h,p,g⟩
    rw [h.unique e,←run_add,show a+(d-1-a+1)=d by omega] at p
    rw [h.unique e,←run_add,show a+(d-1-a+2)=d+1 by omega] at g
    exact ⟨q.1,p,g⟩
  intro g
  refine ⟨_,e,?_,?_⟩
  · rw [←run_add,show a+(d-1-a+1)=d by omega];exact g.2.1
  rw [←run_add,show a+(d-1-a+2)=d+1 by omega];exact g.2.2

theorem available (f : Fires P u j b) (n : Nat) :
    (plate P).clear (rank j) (board P u j n)=true := by
  cases b
  · have q := (plate P).blank (rank j+2) (board P u j n)
    obtain ⟨p,v⟩ := q.mp (release f n)
    exact ((plate P).blank ..).mpr ⟨p,fun i l h =>
      v _ (Int.lt_trans ((plate P).decreasing (by omega)) l) h⟩
  exact (block f n).1

theorem phase (P : Word) (j : Nat) : j<lag P j := by
  have y := length (plate P) 0 (rank j)
  rw [Nat.zero_add] at y
  have d := ((plate P).geometry 0).1
  unfold lag rank at *
  omega

theorem clearFor (f : Fires P u j b) (n : Nat) :
    ClearFor (rail P u j n) (station P u j n) (lag P j) := by
  have d := phase P j
  have l : 2≤(plate P).distance (rank j) := by unfold lag at d;omega
  obtain ⟨a,p⟩ := CopperGuard.clocked (plate P) _ (available f n) l
  have q (i : Nat) (s : Int) :
      run (board P u j n) i s=run (rail P u j n) i (s+↑(tick P u j n)) := by
    have v := congrFun (Ruler.add (base P u) (tick P u j n) i) (s-↑i)
    rw [Ruler.frame,Ruler.frame,
      show s-↑i+↑(tick P u j n+i:Nat)=s+↑(tick P u j n) by omega,Int.sub_add_cancel] at v
    rw [board,rail,←v,run_add]
  have z : station P u j n=Copper.site (plate P) (rank j)+↑(tick P u j n) := by
    unfold station start lag Copper.site;omega
  rw [z]
  unfold FirstRight at a
  simp only [q] at a p
  refine ⟨fun i h => p _ (by unfold CopperGuard.opening;unfold lag at h;omega),?_⟩
  rwa [show Copper.site (plate P) (rank j)+1+↑(tick P u j n)=
    Copper.site (plate P) (rank j)+↑(tick P u j n)+1 by omega] at a

theorem waits (f : Fires P u j b) (n a : Nat) (l : a≤j) :
    Knock (run (rail P u j n) a) (station P u j n) ↔ b=false :=
  (verdict (Nat.lt_of_le_of_lt l (phase P j)) (clearFor f n)).trans (observation f n)

end Rule30.Coupler.Surge
