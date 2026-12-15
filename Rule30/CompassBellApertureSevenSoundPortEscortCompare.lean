import Rule30.CompassBellApertureSevenSoundPortEscortStack

/-!
The one-site continuation after reception checks the full band.
A rightmost difference on any lower ray must spoil the reference
on its way across the stationary receiver.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry
open Tide (pivot spot)
open Ruler (frame)

variable {x y : Row} {q : Int} {D : Nat} {c : Clock} {n i : Nat}

theorem Signal.east (a : Signal x q D) (b : Signal y q D) (h : ∀z>q,y z=x z) :
    ∀z>q-57,y z=x z := by
  intro z l
  by_cases u : q<z
  · exact h z u
  by_cases e : z=q
  · rw [e,a.read,b.read]
  have f : (z-(q-57+1)).toNat<56 := by omega
  have g := (b.1.1 _ f).symm.trans (a.1.1 _ f)
  rw [show q-57+1+↑(z-(q-57+1)).toNat=z by omega] at g
  exact g

theorem Signal.whole (a : Signal x q D) (b : Signal y q D) (h : ∀z>q,y z=x z)
    (s : Nat) (l : s≤D) : ∀z≥q-57-↑s,y z=x z := by
  induction s with
  | zero =>
    intro z g
    by_cases e : z=q-57
    · rw [e];exact (b.2 0 l).trans (a.2 0 l).symm
    exact a.east b h z (by omega)
  | succ s ih =>
    have g := ih (by omega)
    intro z m
    by_cases e : z=q-57-↑(s+1:Nat)
    · apply Classical.byContradiction
      intro u
      have d : Rightmost y x z := ⟨u,fun i v=>g i (by omega)⟩
      have v := (Ruler.front d (s+1)).1
      rw [frame,frame,e,Int.sub_add_cancel] at v
      exact v ((b.2 _ l).trans (a.2 _ l).symm)
    exact g z (by omega)

theorem shift (x : Row) (t s : Nat) (z : Int) :
    run (frame x t) s z=run (run x t) s (z+↑t) := by
  have h := congrFun (Ruler.add x t s) (z-↑s)
  rw [frame,frame,Int.sub_add_cancel,show z-↑s+↑(t+s:Nat)=z+↑t by omega,run_add] at h
  exact h.symm

theorem signalAt (x : Row) (q : Int) (t D : Nat) :
    Signal (frame x t) q D ↔ Signal (run x t) (q+↑t) D := by
  unfold Signal Heard Guard Canal.hit Packet.Has
  simp only [shift,frame,show q-57+↑t=q+↑t-57 by omega,
    show q-57+1+↑t=q+↑t-57+1 by omega,
    show ∀i : Nat,q-57+1+↑i+↑t=q+↑t-57+1+↑i by intros;omega]

theorem stripAt (x : Row) (q : Int) (t : Nat) (h : Strip (frame x t) q) :
    Strip (run x t) (q+↑t) := by
  refine ⟨?_,?_⟩
  · intro i l
    rw [show q+↑t-57+1+↑i=q-57+1+↑i+↑t by omega]
    exact h.guard i l
  intro i l
  rw [show q+↑t-16-↑i=q-16-↑i+↑t by omega]
  exact h.lower i l

def Sounded (c : Clock) (i n : Nat) :=
  Signal (run c.x (c.P*n)) (spot c i n) (duration c i)

theorem raw : Sounded c i n ↔ Signal (c.row n) (pivot c i) (duration c i) :=
  (signalAt ..).symm

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
