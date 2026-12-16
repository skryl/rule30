import Rule30.CouplerFitTrail

/-! A limitation independent of the chosen threshold. Three
ordered initial ages in a common residue class cannot yield
three distinct absolute ages at first full clearance if the
input-age span fits within one eligible period. -/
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

def Admits (j floor c e s : Nat) := floor≤s ∧ s%33=c ∧ 2^j∣e+s
def Initial (j floor c e s : Nat) :=
  Admits j floor c e s ∧ ∀ z,Admits j floor c e z → s≤z

variable {j floor c e f g s t u : Nat}

theorem firstVisit (h : Initial j floor c e s) (l : e≤f) (p : e%33=f%33)
    (v : Admits j floor c f t) : e+s≤f+t := by
  obtain ⟨a,b,z⟩ := v
  have d : e≤f+t := by omega
  have k : Admits j floor c e (f+t-e) := by
    refine ⟨by omega,by omega,?_⟩
    rw [Nat.add_sub_of_le d]
    exact z
  have x := h.2 _ k
  omega

theorem upperBound (h : Initial j floor c g u) (p : e%33=g%33)
    (l : g≤e+2^j*33) (v : Admits j floor c e s) :
    g+u≤e+s+2^j*33 := by
  have z : Admits j floor c (e+2^j*33) s := by
    refine ⟨v.1,v.2.1,?_⟩
    rw [Nat.add_right_comm]
    exact Nat.dvd_add v.2.2 (Nat.dvd_mul_right ..)
  rw [Nat.add_right_comm]
  exact firstVisit h l (by rw [Nat.add_mul_mod_self_right,p]) z

private theorem cancel (j x y : Nat) (h : (2^j*x)%33=(2^j*y)%33) :
    x%33=y%33 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at h
    exact ih (by omega)

private theorem separate (x y : Nat) (u : 2^j∣x) (v : 2^j∣y)
    (p : x%33=y%33) (h : x<y) : x+2^j*33≤y := by
  obtain ⟨a,rfl⟩ := u
  obtain ⟨b,rfl⟩ := v
  have g := cancel j a b p
  have t := Nat.lt_of_mul_lt_mul_left h
  rw [←Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

theorem pair (a : Initial j floor c e s) (b : Initial j floor c f t)
    (d : Initial j floor c g u) (x : e≤f) (y : f≤g)
    (m : e%33=f%33) (p : f%33=g%33) (l : g≤e+2^j*33) :
    e+s=f+t ∨ f+t=g+u := by
  have left := firstVisit a x m b.1
  have right := firstVisit b y p d.1
  have high := upperBound d (m.trans p) l a.1
  rcases Nat.lt_or_eq_of_le left with h|h
  · have z : (e+s)%33=(f+t)%33 := by
      rw [Nat.add_mod,Nat.add_mod f,m,a.1.2.1,b.1.2.1]
    have k := separate _ _ a.1.2.2 b.1.2.2 z h
    exact .inr (by omega)
  exact .inl h

end Rule30.Coupler.Corridor.Fit
