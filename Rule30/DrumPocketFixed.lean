import Rule30.DrumPocketClock
import Rule30.CompassQueueFlareBack

namespace Rule30.MovingReel.Pocket
open ThreadPair (Slot size token front backBit turn evolve act after site shield normal)
open Center.Reverse (word)
open ForwardLoom.Braid (view view_run)
set_option Elab.async false

/-! All finite schedules have the same two exterior backgrounds. -/
open Rotor.Front.Pair.Compass.Queue.Flare (bit Base)
open ThreadPair (block position)

theorem through (f : Program) (p : Row) (n : Nat) (a b : Bool) {k : Nat} (l : k≤n) :
    let z := block (installed (boot (rail f p 0 n) a b)) k
    West z (rail f p k (n-k)) ∧ ∃s,Data z s := by
  induction k with
  | zero =>
    dsimp only [block,position]
    rw [Nat.mul_zero,run,Int.natCast_zero,Int.mul_zero,show ∀z,view z 0=z by
      intro z;funext j;simp [view],Nat.sub_zero]
    have e := start (rail f p 0 n) a b
    exact ⟨e.1,_,e.2⟩
  | succ k ih =>
    have h := ih (by omega)
    dsimp only at h
    rw [show n-k=n-(k+1)+1 by omega,rail] at h
    obtain ⟨s,g⟩ := h.2
    have r := advance h.1 g false
    dsimp only at r ⊢
    rw [show flip (f k) false=false by simp [flip],after,normal] at r
    have same (z : Row) : block z (k+1)=view (run (block z k) 39) (-18) := by
      funext j
      rw [block,block,view_run,view,view,view,Nat.mul_succ,←run_add]
      congr 1;unfold position;omega
    rw [same]
    exact ⟨r.1,_,r.2.1⟩

def ticks (n : Nat) := 78+39*n
def origin (n : Nat) : Int := -37-18*↑n
def phase (n : Nat) : Int := 252+39*↑(ticks n)+origin n
def tail (n : Nat) : Row := fun j=>bit (phase n+(j+1))
def seed (f : Program) (n : Nat) (a b : Bool) := boot (rail f (tail n) 0 n) a b

theorem terminal (f : Program) (n : Nat) (a b : Bool) :
    Base (run (seed f n a b) (ticks n)) (origin n) (phase n) := by
  have w := (through f (tail n) n a b (Nat.le_refl n)).1
  rw [Nat.sub_self,rail] at w
  intro i h
  have e := w (i-origin n-1) (by omega)
  rw [block,installed,view_run,view,view,←run_add,
    show (-36:Int)+(position n+(i-origin n-1))=i by unfold position origin;omega,
    tail,show i-origin n-1+1=i-origin n by omega] at e
  exact e

theorem boundary (f : Program) (n : Nat) (a b : Bool) (j : Int)
    (h : j<origin n-32*↑(ticks n)) : seed f n a b j=bit (252+j) := by
  rw [Rotor.Front.Pair.Compass.Queue.Flare.Back.past (terminal f n a b) j h]
  congr 1;unfold phase;omega

end Rule30.MovingReel.Pocket
