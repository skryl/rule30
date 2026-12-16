import Rule30.CopperQuartetVeto

/-! One reserve places the plate during the middle high and the first detector report during the third high. Another puts the plate strictly after all four real launches. -/
namespace Rule30.Copper.Quartet
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

/-- The numbers used for the active copy only. -/
def coefficient (j : Nat) :=
  2^j*(2*body (iterateSource CTS.next (target false false) j).tape+5)

private theorem values :
    coefficient 0=2053 ∧ coefficient 1=526342 ∧ coefficient 10=529408 ∧
      coefficient 11=2181044224 := by decide +kernel

variable (h n : Nat)

def unit := rate h n*2^K h n
def early := unit h n*4096
def late := rate h n*2^(K h n+100)

theorem short (x y : Bool) : age 0 (tape h x y)≤2^K h n := by
  have l : (tape h x y).length+1+3≤K h n := by
    rw [tape,Weave.length,length]
    have := pos h
    unfold K before R at *
    omega
  have b := Nat.pow_le_pow_right (show 0<(2:Nat) by decide) l
  rw [Nat.pow_add,show 2^3=8 from rfl] at b
  rw [age,Nat.pow_zero,Nat.one_mul]
  have := (Queue.Binary.bounds (tape h x y)).2
  have := Nat.two_pow_pos ((tape h x y).length+1)
  omega

theorem strobe (z j : Nat) :
    (rig h n z).strobe (tape h false false) (K h n+j)=
      2^K h n*coefficient j-age 0 (tape h false false) := by
  change age (K h n+j) (iterateSource CTS.next (root h false false) (K h n+j)).tape-_=_
  rw [plus _ (K h n),show iterateSource CTS.next (root h false false) (K h n)=
    target false false from resultAt h n false false,age,Nat.pow_add,Nat.mul_assoc]
  rfl

variable (z : Nat)
def scale := (rig h n z).period*unit h n
theorem ample : 0<scale h n z :=
  Nat.mul_pos (Unison.bright _) (Nat.mul_pos (positive h n) (Nat.two_pow_pos _))

theorem bracket (j : Nat) :
    scale h n z*(coefficient j-1)≤launch h n z false false (K h n+j) ∧
      launch h n z false false (K h n+j)≤scale h n z*coefficient j := by
  rw [launch,time,strobe,scale,unit,←Nat.mul_assoc, Nat.mul_assoc _ (2^K h n),
    Nat.mul_assoc _ (2^K h n),Nat.mul_sub _ (coefficient j),Nat.mul_one]
  exact ⟨Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (short h n false false) _),
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)⟩

theorem after (x y : Bool) :
    launch h n (late h n) x y (K h n)<(rig h n (late h n)).tick := by
  rw [Socket.tick,duration,launch,time,Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (bounded h n x y) (positive h n))
      (limits h n (late h n)).1) (Unison.bright _)

theorem schedule :
    let z := early h n
    scale h n z*4096≤(rig h n z).tick ∧ (rig h n z).tick<scale h n z*4100 := by
  have b : 2^K h n≤unit h n := Nat.le_mul_of_pos_left _ (positive h n)
  obtain ⟨a,d⟩ := limits h n (early h n)
  have e : delay h n (early h n)<unit h n*4100 := by
    unfold early at *
    omega
  dsimp only
  rw [Socket.tick,duration,scale,Nat.mul_assoc,Nat.mul_assoc]
  exact ⟨Nat.mul_le_mul_left _ a,Nat.mul_lt_mul_of_pos_left e (Unison.bright _)⟩

theorem inside :
    let z := early h n
    let q := rig h n z
    let t := launch h n z false false
    t (K h n)<q.tick ∧ q.tick<t (K h n+1) ∧
      t (K h n+10)<Chant.due q ∧ Chant.due q<t (K h n+11) := by
  have a := (bracket h n (early h n) 0).2
  have b := (bracket h n (early h n) 1).1
  have d := (bracket h n (early h n) 10).2
  have e := (bracket h n (early h n) 11).1
  rw [Nat.add_zero,values.1] at a
  rw [values.2.1] at b
  rw [values.2.2.1] at d
  rw [values.2.2.2] at e
  have s := schedule h n
  have l := ample h n (early h n)
  dsimp only [Chant.due,Chant.links] at *
  omega

end Rule30.Copper.Quartet
