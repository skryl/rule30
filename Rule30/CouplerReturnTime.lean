import Rule30.CouplerReturnWindow
import Rule30.CouplerCorridorLamp

/-! The legal strobe is determined by the first fully cleared
band after a common threshold, regardless of the bit on its tap. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)

def depth (P : Word) (q h : Nat) (w : Word) :=
  (panel (prog P)).P*duration P q h w/33
def floorTime (P : Word) (q h : Nat) := 2^(rank q h)*(start P q h-1)
def Legal (P : Word) (q h : Nat) (w : Word) (d s : Nat) :=
  floorTime P q h≤s ∧ Corridor.length d=(panel (prog P)).P*s ∧ 2^(rank q h)∣age w+s

theorem enough (x : w.length=length q h) : 0<age w ∧ age w≤2^(rank q h) := by
  obtain ⟨a,u⟩ := Queue.range 0 (Weave.input w)
  have z : 2^h*(4*q+3)≤(2^(h+1)-1)*(4*q+3) := by
    apply Nat.mul_le_mul_right
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos h
    omega
  refine ⟨a,Nat.le_trans u (Nat.pow_le_pow_right (by decide) ?_)⟩
  rw [Queue.limit,Weave.length,x]
  unfold length rank index date
  omega

theorem range (P : Word) (q h : Nat) (w : Word) :
    start P q h≤multiple P q h w ∧ multiple P q h w<start P q h+33 ∧
    multiple P q h w%33=residue (power P) (rank q h) (age w) :=
  locates _ _ (Nat.mod_lt _ (by decide))

theorem timing (P : Word) (x : w.length=length q h) :
    floorTime P q h≤duration P q h w ∧
    age w+duration P q h w=2^(rank q h)*multiple P q h w := by
  have a := (prepared P q h).1
  have y := (enough x).2
  have l : floorTime P q h+2^(rank q h)≤2^(rank q h)*multiple P q h w := by
    rw [floorTime,←Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by have := (range P q h w).1;omega)
  exact ⟨by unfold duration;omega,Nat.add_sub_of_le (by omega)⟩

theorem fits (P : Word) (x : w.length=length q h) :
    0<depth P q h w ∧ Corridor.length (depth P q h w)=(panel (prog P)).P*duration P q h w := by
  have a := (prepared P q h).1
  have g := (timing P x).1
  have e := congruent (power P) (rank q h) (age w) (multiple P q h w) (range P q h w).2.2
  rw [←(timing P x).2,Nat.mul_add] at e
  have l : 33≤2^(power P)*duration P q h w := by
    have t : 33≤bound q := Nat.le_trans (by decide : 33≤2^6)
      (Nat.pow_le_pow_right (by decide) (by omega : 6≤96*q+160))
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (by omega : 33≤start P q h-1)
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) g)
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have req (y z : Nat) (i : (y+z)%33=(y+2)%33) (v : 33≤z) :
      0<z/33 ∧ 33*(z/33)+2=z := by omega
  rw [depth,period]
  exact req _ _ e l

theorem legal (P : Word) (x : w.length=length q h) :
    Legal P q h w (depth P q h w) (duration P q h w) :=
  ⟨(timing P x).1,(fits P x).2,_,(timing P x).2⟩

theorem least {d s : Nat} (x : w.length=length q h) (g : Legal P q h w d s) :
    duration P q h w≤s := by
  obtain ⟨l,t,k,u⟩ := g
  have e := (enough x).1
  have y : start P q h-1<k := by
    have p : floorTime P q h<age w+s := Nat.lt_of_le_of_lt l (Nat.lt_add_of_pos_left e)
    rw [u] at p
    exact Nat.lt_of_mul_lt_mul_left p
  have z : k%33=residue (power P) (rank q h) (age w) := by
    rw [←unique,←u,Nat.mul_add,←period,←t,Corridor.length,
      Nat.add_comm (33*d),←Nat.add_assoc,Nat.add_mul_mod_self_left]
  obtain ⟨_,v,f⟩ := range P q h w
  have r : multiple P q h w≤k := by omega
  have p := Nat.mul_le_mul_left (2^(rank q h)) r
  rw [←u,←(timing P x).2] at p
  exact Nat.le_of_add_le_add_left p

end Rule30.Coupler.Return
