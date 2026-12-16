import Rule30.TrackPairReadTokens

/-! Expand the low-first binary proposal into one bit per row with
a single geometric multiplier and a mask. -/
namespace Rule30.TrackPairRead.Wide
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Serial (mark markSize)
set_option Elab.async false
set_option maxHeartbeats 1900000

def bits (w : Word) := mark w-2^w.length

def spread (pitch n x : Nat) :=
  x*rep (2^(pitch-1)) n &&& rep (2^pitch) n

variable {s n i j : Nat} {f : Nat → Nat}

theorem sizeBits (w : Word) : bits w<2^w.length := by
  have h := markSize w
  rw [Nat.pow_succ] at h
  unfold bits
  omega

theorem bitMark (w : Word) : mark w=2^w.length+bits w :=
  (Nat.add_sub_of_le (markSize w).1).symm

theorem bitsNext (b : Bool) (w : Word) : bits (b::w)=2*bits w+b.toNat := by
  rw [bits,mark,bitMark w,List.length_cons,Nat.pow_succ]
  omega

theorem bitAt (w : Word) (i : Nat) : (bits w).testBit i=symbol w i := by
  induction w generalizing i with
  | nil => change (0:Nat).testBit i=(_ : Bool);simp [symbol]
  | cons b w ih =>
    rw [bitsNext]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases b <;> simp [symbol] <;> omega
    | succ i =>
      rw [←Nat.testBit_div_two,show (2*bits w+b.toNat)/2=bits w by cases b <;> simp <;> omega,ih]
      simp [symbol]

theorem readCell (h : small (2^s) f n) (l : i<n) (a : j<s) :
    (poly (2^s) f n).testBit (s*i+j)=(f i).testBit j := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have u := front (n:=n) (f:=f) (h 0 (by omega))
    cases i with
    | zero =>
      rw [Nat.mul_zero,Nat.zero_add,←u.1,Nat.testBit_mod_two_pow]
      simp [a]
    | succ i =>
      rw [Nat.mul_succ,Nat.add_right_comm,←Nat.testBit_div_two_pow,u.2]
      exact ih (fun k q => h (k+1) (by omega)) (by omega : i<n)

theorem rake (h : 0<s) (n x : Nat) :
    (x &&& rep (2^s) n)=poly (2^s) (fun i => (x.testBit (s*i)).toNat) n := by
  have t := Nat.one_lt_two_pow (Nat.ne_of_gt h)
  rw [series t]
  induction n generalizing x with
  | zero => simp [poly]
  | succ n ih =>
    let y := poly (2^s) (fun _ => 1) (n+1)
    have d := front (n:=n) (f:=fun _ => 1) t
    have e := Nat.mod_add_div (x &&& y) (2^s)
    unfold y at e
    have l : 2∣2^s := Nat.dvd_trans (Nat.dvd_refl _) (by
      simpa using Nat.pow_dvd_pow 2 (show 1≤s from h))
    have v : x%2=(x.testBit 0).toNat := by
      rw [Nat.testBit_zero];by_cases u : x%2=1 <;> simp [u] <;> omega
    rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,d.1,d.2,Nat.and_one_is_mod,
      Nat.mod_mod_of_dvd x l,v,ih] at e
    rw [←e,poly,Nat.mul_zero]
    congr 2
    apply same
    intro i _
    rw [Nat.testBit_div_two_pow,Nat.mul_succ]

theorem spreadBits (w : Word) (l : w.length<s) (u : 1<s) :
    spread s w.length (bits w)=poly (2^s) (fun i => (symbol w i).toNat) w.length := by
  have a := Nat.one_lt_two_pow (by omega : s-1≠0)
  have b := Nat.lt_of_lt_of_le (sizeBits w)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : w.length≤s-1))
  rw [spread,rake (by omega),constant a]
  apply same
  intro i d
  have t : s*i=(s-1)*i+i := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left i (by omega : 0<s)
    omega
  rw [t,readCell (expand b) d (by omega : i<s-1),bitAt]

theorem source (w : Word) (l : w.length<s) (u : 1<s) (v : 8^w.length≤2^s-8) :
    (4*rep (2^s) w.length+2*spread s w.length (bits w))%(2^s-8)=Queue.body w := by
  have b : 8≤2^s := by have := Nat.pow_pos (by decide : 0<8) (n:=w.length);omega
  rw [spreadBits w l u,constant (Nat.one_lt_two_pow (by omega : s≠0)),factor,plus,literal]
  exact substitute b (by rw [←literal];exact Nat.lt_of_lt_of_le (byte w) v)

end Rule30.TrackPairRead.Wide
