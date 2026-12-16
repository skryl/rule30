import Rule30.TrackStampDecode

/-! Remove the factors of eight. A generated low has a final
octal digit 6, while a generated high has one extra factor and
an odd quotient. -/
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

def split (n : Nat) : Nat × Nat :=
  if h : 0<n ∧ n%8=0 then
    let p := split (n/8)
    (p.1+1,p.2)
  else (0,n)
termination_by n
decreasing_by omega

theorem divide (k n : Nat) (h : n%8≠0) : split (unit k*n)=(k,n) := by
  induction k with
  | zero =>
    rw [show unit 0=1 by rfl,Nat.one_mul,split,dif_neg (by omega)]
  | succ k ih =>
    have a := Nat.mul_pos (pos k) (show 0<n by omega)
    rw [succ,Nat.mul_assoc,split,dif_pos (by omega),Nat.mul_div_cancel_left _ (by decide),ih]

def analyse (d : Nat) :=
  let p := split (stamp (unpack d) d)
  if p.2%2=1 then (p.1-1,true,p.2-1) else (p.1,false,(p.2-6)/8)

theorem parsed {x u : Word} {d k q : Nat} {b : Bool}
    (g : x.length≤k)
    (e : stamp x d=unit k*(body (b::u)+2+16*q)) :
    analyse d=(k,b,body u+2*q) := by
  have r : unpack d=x :=
    generated (b:=b) (u:=u) (q:=2*q) g (by rw [e];congr 1;omega)
  rw [analyse,r,e]
  cases b
  · rw [body,Bool.toNat_false,divide _ _ (by omega)]
    dsimp only
    rw [if_neg (by omega)]
    congr 2
    omega
  have a := Queue.twice u
  have v : unit k*(body (true::u)+2+16*q)=unit (k+1)*(body u+1+2*q) := by
    rw [body,Bool.toNat_true,succ,Nat.mul_comm 8 (unit k),Nat.mul_assoc]
    congr 1;omega
  rw [v,divide _ _ (by omega)]
  dsimp only
  rw [if_pos (by omega)]
  congr 2
  omega

def decode (n : Nat) : Word :=
  if h : n%8=4 ∨ n%8=6 then decide (n%8=6)::decode (n/8) else []
termination_by n
decreasing_by omega

theorem resumed (u : Word) (a : Nat) :
    decode (body u+unit (u.length+1)*a)=u := by
  induction u with
  | nil =>
    rw [body,Nat.zero_add,List.length_nil,show unit (0+1)=8 by rfl,decode,dif_neg (by omega)]
  | cons b u ih =>
    rw [body,List.length_cons,succ (u.length+1),Nat.mul_assoc]
    generalize unit (u.length+1)*a=t at ih ⊢
    have z : b.toNat=0 ∨ b.toNat=1 := by cases b <;> decide
    rw [decode,dif_pos (by omega),show (4+2*b.toNat+8*body u+8*t)/8=body u+t by omega,ih]
    congr 1
    cases b
    · rw [Bool.toNat_false,decide_eq_false (by omega)]
    rw [Bool.toNat_true,decide_eq_true (by omega)]

end Rule30.TrackStamp
