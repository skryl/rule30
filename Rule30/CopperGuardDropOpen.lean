import Rule30.CopperGuardDropGeometry

/-!
Within the actual leading-zero pop the half-period complement
forces a high on the same head ray. The cell immediately west is
open then or it becomes open in one more ordinary tick.
-/
namespace Rule30.Copper.GuardDrop
open Rotor.Front.Pair.Compass
open GuardRetry
open GuardFork (Socket)
open Queue.Tower.Sentry.Canal (Lower hit)
open Queue.Binary (age body)
open Ruler (frame)

open Pulse (Word)

def half (n i : Nat) := (socket n).period*2^(i+1)
def voltage (n i s : Nat) := run (initialRow n false) s (emitter n i s)
def Open (n i s : Nat) :=
  run (initialRow n false) s (emitter n i s-1)=false

variable (n i : Nat)

theorem length (w : Word) (e : (current false i).tape=false::w) :
    tick n false (i+1)=tick n false i+(socket n).period*(2^i*3) := by
  have g : (current false (i+1)).tape=w := by
    rw [current,Queue.Flare.Focus.Path.successor,CTS.next]
    rw [current] at e
    rw [e];rfl
  have z := GuardRetry.absolute false (i+1)
  have y := GuardRetry.absolute false i
  have p : age i (false::w)+2^i*3=age (i+1) w := by
    rw [age,age,body,Nat.pow_succ,Nat.mul_assoc (2^i) 2,←Nat.mul_add]
    apply congrArg ((2^i)*·)
    rw [show false.toNat=0 by rfl];omega
  rw [g] at z
  rw [e] at y
  rw [tick,tick,←Nat.mul_add]
  exact congrArg ((socket n).period*·) (by omega)

theorem roomFor (w : Word) (e : (current false i).tape=false::w) :
    tick n false i+half n i+2<tick n false (i+1) := by
  rw [length n i w e,half,fixedPeriod,Nat.pow_succ]
  have := Nat.two_pow_pos i
  omega

theorem tapAt (h : i≤count n) (u : Nat) :
    voltage n i ((socket n).period*u)=
      (GuardRetry.board n false).row u ((GuardRetry.board n false).tap (i+1)) := by
  have g : (GuardRetry.board n false).tap (i+1)=(clock n).tap (i+1) :=
    GuardRetry.tap n _ _ (Nat.succ_le_succ h)
  rw [g]
  exact GuardRetry.physical n false _ _

theorem rising (h : i≤count n) :
    let t := tick n false i
    voltage n i t=true ∨ voltage n i (t+half n i)=true := by
  dsimp only
  have g := ((GuardRetry.board n false).front (stamp false i) (i+1)).1
  rw [tick,half,←Nat.mul_add,tapAt n i h,tapAt n i h]
  exact (show ∀ a b : Bool,b≠a → a=true ∨ b=true by decide) _ _ g

def Window (n i s : Nat) :=
  tick n false i≤s ∧ s+1<tick n false (i+1) ∧
  ((s=tick n false i ∨ s=tick n false i+1) ∨
    (s=tick n false i+half n i ∨ s=tick n false i+half n i+1)) ∧ Open n i s

theorem gate (s : Nat) (e : voltage n i s=true) : Open n i s ∨ Open n i (s+1) := by
  cases a : run (initialRow n false) s (emitter n i s-1) with
  | false => exact Or.inl a
  | true =>
    right
    change run (initialRow n false) s (emitter n i s)=true at e
    rw [Open,show emitter n i (s+1)-1=emitter n i s by unfold emitter;omega,run,step,a,e]
    rfl

theorem available (h : i≤count n) (w : Word) (e : (current false i).tape=false::w) :
    ∃ s, Window n i s := by
  have r := roomFor n i w e
  rcases rising n i h with a|a <;> rcases gate n i _ a with g|g
  · exact ⟨_,by omega,by omega,Or.inl (Or.inl rfl),g⟩
  · exact ⟨_,by omega,by omega,Or.inl (Or.inr rfl),g⟩
  · exact ⟨_,by omega,by omega,Or.inr (Or.inl rfl),g⟩
  exact ⟨_,by omega,by omega,Or.inr (Or.inr rfl),g⟩

end Rule30.Copper.GuardDrop
