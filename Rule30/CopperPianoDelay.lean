import Rule30.CopperPianoPrice

/-! The distance from the sender to the stationary detector approximates the exact phase-zero write duration to less than one link. Any authentic launch in the resulting interval has the prescribed full tape and rank. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (q : Socket) (u : Word)

def Ready := q.elapsed+age 0 u=517*2^q.command
def unit := q.period*2^q.command
def gap := 2098689*unit q
def links := (gap q-73)/129
def due := q.tick+1+(72+129*links q)
def closeAt (t : Nat) := due q≤t ∧ t≤due q+128

theorem range : closeAt q (q.tick+gap q) := by
  have a : 0<unit q := Nat.mul_pos (Unison.bright q) (Nat.two_pow_pos _)
  unfold closeAt due links gap
  omega

theorem window {n : Nat} (l : 128<q.period) :
    closeAt q (q.period*n) ↔ n=q.elapsed+2098689*2^q.command := by
  have g : q.tick+gap q=q.period*(q.elapsed+2098689*2^q.command) := by
    rw [Socket.tick,gap,unit,Nat.mul_add,Nat.mul_left_comm 2098689]
  have h := range q
  rw [g] at h
  refine ⟨?_,fun e => e.symm ▸ h⟩
  intro f
  have away (i j : Nat) (p : closeAt q (q.period*i)) (r : closeAt q (q.period*j)) : i≤j := by
    apply Nat.le_of_not_gt
    intro z
    have b := Nat.mul_le_mul_left q.period (show j+1≤i from z)
    rw [Nat.mul_succ] at b
    unfold closeAt at *
    omega
  exact Nat.le_antisymm (away _ _ f h) (away _ _ h f)

variable {q u}
theorem reserve (h : Ready q u) : q.tick+1<links q := by
  have a : 0<unit q := Nat.mul_pos (Unison.bright q) (Nat.two_pow_pos _)
  have b := Nat.mul_le_mul_left q.period (show q.elapsed≤517*2^q.command by unfold Ready at h;omega)
  rw [Nat.mul_left_comm q.period] at b
  change q.tick≤517*unit q at b
  unfold links gap
  omega

theorem nextAge {i : Nat} {v : Word} {m : Nat}
    (h : Ready q u) (l : 128<q.period) (e : age 0 u+m=age i v) :
    closeAt q (q.period*m) ↔ i=q.command+1 ∧ v=successorWord := by
  rw [window q l]
  unfold Ready at h
  constructor
  · intro z
    apply unique
    rw [price,←e]
    omega
  rintro ⟨rfl,rfl⟩
  rw [price] at e
  omega

theorem front (h : Ready q u) :
    run (Chant.board q u) q.tick (Chant.port q)=true := by
  rw [Unison.readPort]
  apply Unison.sign (v:=[false,false,false,false,false,false,false])
  rw [Nat.add_comm]
  exact h.trans (Aria.weight _).symm

end Rule30.Copper.Piano
