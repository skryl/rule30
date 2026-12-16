import Rule30.CouplerTrailAfter

/-! A length-only threshold followed by the first legal full
Queue clearance. Setup uses the ordinary initial tape age,
with no separate access to any control inputs. -/
namespace Rule30.Coupler.Corridor.Fit
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend.Rise
open Queue.Flare.Focus.Path (elapsed state live)
open HiddenTile.Ivy.Fifo (Word line config)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (load printed)
open CTS (initial next halted)
set_option maxHeartbeats 420000
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option Elab.async false

open Bobbin (q tape stamp moment)
open Terminal (socket ray pin Landing echoAt)
open ForwardLoom.Bobbin (blank offset tip)
open ForwardLoom.Bobbin.Fifo (scan children sweep birth printedAt)
open HiddenTile.Ivy.Fifo (table tick)
local notation "cursor" => ForwardLoom.Bobbin.Fifo.phase
open Trail (rankAt)

def index (u : Word) := (u.length+68)/100
def step (n : Nat) := 2^(rankAt n+1)
def gate (n r : Nat) := 2^(30*n+107+10*r)
def shift (e : Nat) := (25*e+2)%33
def multiple (n e r : Nat) := gate n r+1+shift e
def elapsedAt (n e r : Nat) := step n*multiple n e r-e
def depthAt (n e r : Nat) := 2^74*elapsedAt n e r/33
def threshold (n r : Nat) := 2^74*(step n*gate n r)

variable (n e r : Nat)

theorem size (u : Word) : 0<launch 0 u ∧ launch 0 u≤step (index u) := by
  obtain ⟨v,h⟩ := Queue.range 0 u
  refine ⟨v,Nat.le_trans h (Nat.pow_le_pow_right (by decide) ?_)⟩
  unfold Queue.limit rankAt Trail.date index
  omega

theorem enough (h : e≤step n) :
    threshold n r≤2^74*elapsedAt n e r ∧
    e+elapsedAt n e r=step n*multiple n e r := by
  have u : step n*gate n r+step n≤step n*multiple n e r := by
    rw [multiple,Nat.mul_add,Nat.mul_add,Nat.mul_one];omega
  exact ⟨Nat.mul_le_mul_left _ (by unfold elapsedAt;omega),
    Nat.add_sub_of_le (by omega)⟩

theorem unitMod : step n%33=4 := by
  rw [step,show rankAt n+1=10*(78*n)+202 by unfold rankAt Trail.date;omega,
    Trail.repeatMod]

theorem gateMod : gate n r%33=29 := by
  rw [gate,show 30*n+107+10*r=10*(3*n+r)+107 by omega,Trail.repeatMod]

theorem coefficient : (2^74*step n)%33=31 := by
  rw [Nat.mul_mod,unitMod]

theorem exactMod :
    (2^74*(step n*multiple n e r))%33=(2^74*e+2)%33 := by
  have h := gateMod n r
  rw [←Nat.mul_assoc,Nat.mul_mod,coefficient,multiple,shift,
    Nat.add_mod (2^74*e),Nat.mul_mod (2^74) e,show 2^74%33=16 by decide]
  omega

theorem small : 0<step n := Nat.two_pow_pos _

theorem calibration (h : e≤step n) :
    0<depthAt n e r ∧ length (depthAt n e r)=2^74*elapsedAt n e r := by
  have f := exactMod n e r
  obtain ⟨p,t⟩ := enough n e r h
  rw [←t,Nat.mul_add] at f
  have l : 33≤2^74*elapsedAt n e r :=
    Nat.le_trans (Nat.le_trans (by decide : 33≤2^74)
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos (small n)
        (show 0<gate n r from Nat.two_pow_pos _)))) p
  have req (y z : Nat) (i : (y+z)%33=(y+2)%33) (v : 33≤z) :
      0<z/33 ∧ 33*(z/33)+2=z := by omega
  exact req _ _ f l

end Rule30.Coupler.Corridor.Fit
