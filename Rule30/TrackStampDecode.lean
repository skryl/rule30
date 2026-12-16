import Rule30.TrackSyncResult

/-! The elapsed strobe count to the standard octal Queue probe
contains the whole initial word as consecutive octal digits.
This decoder takes neither a length nor a command number. -/
namespace Rule30.TrackStamp
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Queue.Tower.Sentry.Canal
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track
open TrackBeacon (Word tip queue)
set_option Elab.async false
set_option maxRecDepth 5500

open Queue (body)

def unpack (d : Nat) : Word :=
  if h : d%8=1 ∨ d%8=3 then decide (d%8=1)::unpack (d/8) else []
termination_by d
decreasing_by omega

def stamp (x : Word) (d : Nat) := body x+1+d

def unit (k : Nat) := 2^(3*k)

theorem succ (k : Nat) : unit (k+1)=8*unit k := by
  rw [unit,unit,Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

theorem pos (k : Nat) : 0<unit k := Nat.two_pow_pos _

theorem peel (b : Bool) (x : Word) (k c d : Nat)
    (e : stamp (b::x) d=unit (k+1)*c) :
    d%8=(if b then 1 else 3) ∧ stamp x (d/8)=unit k*c := by
  rw [stamp,body,succ,Nat.mul_assoc] at e
  rw [stamp]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega

theorem recover (x : Word) (d k c : Nat)
    (h : x.length≤k) (u : c%8=6 ∨ c%8=0) (e : stamp x d=unit k*c) :
    unpack d=x := by
  induction x generalizing k d with
  | nil =>
    rw [unpack,dif_neg]
    intro z
    rw [stamp,body] at e
    cases k with
    | zero =>
      rw [show unit 0=1 by rfl,Nat.one_mul] at e
      omega
    | succ k =>
      rw [succ,Nat.mul_assoc] at e
      omega
  | cons b x ih =>
    rw [List.length_cons] at h
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨f,l⟩ := peel b x k c d e
      have z : d%8=1 ∨ d%8=3 := by rw [f];cases b <;> decide
      have a : decide (d%8=1)=b := by rw [f];cases b <;> decide
      rw [unpack,dif_pos z,a,ih _ _ (by omega) l]

theorem generated {x u : Word} {d k q : Nat} {b : Bool}
    (g : x.length≤k)
    (e : stamp x d=unit k*(body (b::u)+2+8*q)) :
    unpack d=x := by
  refine recover x d k _ g ?_ e
  rw [body]
  cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

end Rule30.TrackStamp
