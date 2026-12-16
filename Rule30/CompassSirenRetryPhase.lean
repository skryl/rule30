import Rule30.CompassSirenRetryTime

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Retry

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch)

/-!
The factors 5, 7 and 13 divide 4096−1. The extra copy of 0110 adds
2484, which is a unit modulo their product with inverse 209.
-/

theorem wrap (e k : Nat) : 2^(e+12*k)%455=2^e%455 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Nat.pow_add _ _ 12,show 2^12=4096 from rfl]
    omega

theorem fold (v u : Tape) :
    body (render (v++u))%455=(body (render v)+body (render u))%455 := by
  have h : 2^(3*(render v).length)%455=1 := by
    rw [length,←Nat.mul_assoc,show 3*4=12 from rfl,
        ←Nat.zero_add (12*v.length),wrap]
  rw [join,Queue.append,Nat.add_mod,Nat.mul_mod,h,Nat.one_mul,←Nat.add_mod,Nat.add_mod_mod]

theorem copies (k : Nat) : body (render (train k))%455=2484*k%455 := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [rear,fold,Nat.add_mod,ih,←Nat.add_mod]
    change (2484*n+2484)%455=_
    rw [Nat.mul_succ]

theorem mass (N k : Nat) (u : Tape) (l : k≤N) :
    body (render ((train (N-k)++u)++train (2*k)))%455=
      (2484*N+body (render u)+2484*k)%455 := by
  rw [fold,Nat.add_mod,fold,Nat.add_mod _ (body (render u)),copies,
      copies]
  omega

theorem inverse (e : Nat) : ∃ d, (2^e*d)%455=1 := by
  refine ⟨2^(11*e),?_⟩
  rw [←Nat.pow_add,show e+11*e=0+12*e by omega,wrap]

theorem solve (e C R : Nat) : ∃ k<455, 2^e*(C+2484*k)%455=R%455 := by
  obtain ⟨d,h⟩ := inverse e
  let A := d*R
  let b := A%455+455-C%455
  let k := 209*b%455
  have w : 2484*k%455=b%455 := by
    dsimp only [k]
    rw [Nat.mul_mod_mod]
    omega
  have p : (C+2484*k)%455=A%455 := by
    rw [Nat.add_mod,w]
    dsimp only [b]
    omega
  refine ⟨k,Nat.mod_lt _ (by decide),?_⟩
  rw [Nat.mul_mod,p,←Nat.mul_mod]
  change 2^e*(d*R)%455=_
  rw [←Nat.mul_assoc,Nat.mul_mod,h,Nat.one_mul,Nat.mod_mod]

end Rule30.Rotor.Front.Pair.Compass.Siren.Retry
