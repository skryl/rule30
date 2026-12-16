import Rule30.CopperPrismNested

/-! The common eastern movie has a computable slot-free limit. It has all the raw heads on one orbit. We make no periodicity claim for its western tail and give it no local receiver. -/
namespace Rule30.Copper.Prism
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)
open CTS (Program Config halted)
open Siren (after add Tape Cell plain)
open Plan (Target)
set_option maxRecDepth 4096
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal
open Queue.Binary (parse Move)
open Repetition
variable (p : Target) (w : Word)
theorem shallow (n : Nat) : (socket p w n).ray≤-(n:Int) := by
  induction n with
  | zero => simpa using (socket p w 0).east
  | succ n ih =>
    have g : (socket p w (n+1)).ray<(socket p w n).ray :=
      (socket p w n).clock.decreasing
        (show command n+1<command (n+1)+1 by unfold command;omega)
    omega

/-- A slot-free computable initial row, deliberately without an assertion
of periodicity at its western end. No simulated prefix enters its definition. -/
def limitRow : Row := fun i =>
  let c := (socket p [] 0).clock
  c.row (GuardBank.adjust c (command (-i).toNat+1)+age 0 (input w)) i

theorem cell (i : Int) :
    limitRow p w i=(socket p w (-i).toNat).seed (input w) i := by
  rw [Socket.above _ _ _ (by have := shallow p w (-i).toNat;omega)]
  rfl

theorem extension (j : Nat) (i : Int) (h : (socket p w j).ray≤i) :
    limitRow p w i=(socket p w j).seed (input w) i := by
  rw [cell]
  rcases Nat.le_total j (-i).toNat with e|e
  · exact overlap p w e i h
  exact (overlap p w e i (by have := shallow p w (-i).toNat;omega)).symm

theorem allTime (j t : Nat) (i : Int) (h : (socket p w j).ray≤i) :
    frame (limitRow p w) t i=frame (x p w j) t (i-(socket p w j).station) := by
  rw [board,Socket.physical]
  exact Ruler.same (extension p w j) _ _ h

theorem raw (j : Nat) :
    frame (limitRow p w) (socket p w j).tick (socket p w j).ray=head p w j := by
  rw [allTime p w j _ _ (Int.le_refl _)]
  exact preserved p w (Nat.le_refl j)

theorem uniform (j : Nat) :
    frame (limitRow p w) (socket p w j).tick (socket p w j).ray=false ↔ Mark p w j := by
  rw [raw,low]

theorem cofinal : Yes p w ↔ ∀ m, ∃ j≥m,
    frame (limitRow p w) (socket p w j).tick (socket p w j).ray=false := by
  constructor
  · intro h m
    obtain ⟨j,l,e⟩ := consecutive p w h m 1
    exact ⟨j,l,(uniform p w _).mpr (e 0 (by decide))⟩
  intro h
  obtain ⟨j,_,e⟩ := h 0
  exact honest p w ((uniform p w _).mp e)

end Rule30.Copper.Prism
