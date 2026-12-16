
import Rule30.CopperGuardChimeResult

/-!
Once the initial queue has been consumed, its age is eventually
smaller than even the shortest raw dequeue. This gives a complete
Chime reading inside every such command. The station uses only
a fixed local predicate and has no command counter or deadline.
-/
namespace Rule30.Copper.GuardPrompt
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime

open Queue.Binary (bounds wait pop)
open Queue.Fast (shape)

variable {p : Program} {w : Word} {j : Nat}

theorem spacing (h : live p w (j+1)) :
    tick p w j+scale p*2^j≤tick p w (j+1) := by
  obtain ⟨d,_,a,g⟩ := command p w 0 h
  obtain ⟨k,b,v,u,e⟩ := (a d).mpr rfl
  rw [show (shape p).sum=(raw p).length from Queue.Fast.size _] at u
  have l : live p w j := fun i f => h i (by omega)
  obtain ⟨rfl,_⟩ := (unique p w 0 l k _).mp u
  rw [g]
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  rw [e,wait,pop]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by split <;> decide)) (Nat.le_add_right _ _)

theorem horizon (w : Word) (l : w.length+3≤j) : age 0 w+2≤2^j := by
  have a := (bounds w).2
  have g := Nat.pow_le_pow_right (by decide : 0<2) l
  rw [show w.length+3=w.length+1+2 by omega,Nat.pow_add] at g
  rw [age,Nat.pow_zero,Nat.one_mul]
  have := Nat.two_pow_pos (w.length+1)
  omega

def Contact (x : Row) (a b : Nat) :=
  ∃t,a≤t ∧ t+11<b ∧ flag (readRow (run x t))=true

theorem interval (p : Program) (a r u v : Nat)
    (g : u+scale p*(a+2)≤v) :
    Contact (install p a r) u v ↔ r<a := by
  constructor
  · rintro ⟨t,_,_,e⟩
    exact Nat.lt_of_not_ge (fun z => held p a r z t ((crop _ _).mp e))
  intro e
  obtain ⟨t,l,b,f⟩ := recurrent p a r e u
  refine ⟨t,l,?_,(crop _ _).mpr f⟩
  have m := Nat.mul_le_mul_left (scale p) (Nat.sub_le a r)
  have s := large p
  rw [Nat.mul_add] at g
  rw [distance] at b
  unfold width at *
  omega

theorem report (r : Nat) (h : live p w (j+1)) (l : w.length+3≤j) :
    Contact (origin p w r) (tick p w j) (tick p w (j+1)) ↔ r<age 0 w :=
  interval p _ _ _ _ (Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (horizon _ l)) _) (spacing h))

open Track.Fixed (source)

theorem during (x y : Nat) (h : active x y (j+1)) (l : (tape x y).length+3≤j) :
    Contact (row x y) (atTime x y j) (atTime x y (j+1)) ↔
      Halts CTS.next CTS.halted (CTS.initial source (tape x y)) := by
  rw [loaded_row]
  exact (report (reference y) h l).trans
    ((ordered compare 0 y y x).trans ((outcome x y).symm.trans
      (Track.Fixed.correct compare (start x y)).symm))

end Rule30.Copper.GuardPrompt
