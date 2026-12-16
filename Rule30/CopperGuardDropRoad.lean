import Rule30.CopperGuardDropRecover
import Rule30.CouplerCopyPulse

/-!
The early emissions are actual moving one-bit signals. No complete
Canal packet departs at those openings. The unique full trajectory
on this installation starts 72 ticks after the chosen contact.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Queue.Tower.Sentry.Canal (Pulse)

variable (n : Nat) (b : Bool)

theorem installed :
    Coupler.Panel (run (initialRow n b) (T n)) (top (T n)) := by
  have g : Coupler.Panel _ _ := GuardRetry.fit n (input b)
  have z := (socket n).place
  rw [size] at z
  rw [GuardRetry.installed,startRow]
  constructor
  · intro i
    rw [Copper.translate,show (socket n).station+(top (T n)-↑i)=(socket n).port-↑i by omega]
    exact g.1 i
  intro i h
  rw [Copper.translate,show (socket n).station+(top (T n)+1+↑i)=(socket n).port+1+↑i by omega]
  exact g.2 _ h

theorem when (t : Nat) (p : Int) :
    Pulse (run (initialRow n b) t) p ↔ b=false ∧
      ∃ m : Nat, t=T n+(72+129*m) ∧ p=top (T n)-41*↑m := by
  rw [Coupler.Copy.complete (installed n b),←size]
  exact and_congr (iff_of_eq (congrArg (·=false) (capture n b))) Iff.rfl

theorem unissued (t : Nat) (h : t<T n+72) (p : Int) :
    ¬Pulse (run (initialRow n b) t) p := by
  rw [when]
  rintro ⟨_,m,a,_⟩
  omega

theorem only (t : Nat) :
    Pulse (run (initialRow n b) t) 0 ↔ b=false ∧ t=130*T n+201 := by
  rw [when,top]
  constructor
  · rintro ⟨e,m,u,v⟩
    exact ⟨e,by omega⟩
  rintro ⟨e,rfl⟩
  exact ⟨e,T n+1,by omega,by omega⟩

end Rule30.Copper.GuardDrop
