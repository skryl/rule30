import Rule30.TrackChime

namespace Rule30.TrackChime
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
open ForwardLoom.Trio (raw tape)
open TrackClock
set_option Elab.async false

variable {P w : Word} {i j k l h d e : Nat}

theorem room (w : Word) : 2^(3*w.length)≤2*body w+1 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl,body]
    omega

theorem bits (w : Word) : (signals w).log2=3*w.length-2 := by
  cases w with
  | nil => simp [signals,body]
  | cons b w =>
    have h := room w
    have v := bounded (b::w)
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl] at v
    have n := Nat.two_pow_pos (3*w.length)
    have m : signals (b::w)≠0 := by rw [signals,body];omega
    have a : 3*w.length+1≤(signals (b::w)).log2 := by
      rw [Nat.le_log2 m,Nat.pow_succ,signals,body]
      omega
    have c : (signals (b::w)).log2<3*w.length+2 := by
      rw [Nat.log2_lt m,Nat.pow_add,show 2^2=4 from rfl,signals]
      omega
    rw [List.length_cons];omega

theorem board (P : Word) : widths (table P) =
    [34,34,22,22,34,3*(8*P.length+4)-2,0,0] := by
  have h : widths (table P)=((Shape.appendants P).map List.length).map (fun n=>3*n-2) := by
    simp only [widths,bits]
    rfl
  rw [h,Shape.lengths]
  rfl

theorem field (P : Word) (hP : 0<P.length) :
    width (table P)=24*P.length+11 := by
  rw [Rotor.Front.Pair.Compass.Queue.width,board]
  simp only [List.foldr_cons,List.foldr_nil]
  simp only [show Nat.max=(Max.max : Nat → Nat → Nat) from rfl]
  omega

theorem ticks (P : Word) (hP : 0<P.length) :
    (panel (table P)).P=2^(192*P.length+92) := by
  change 2*2^((data (table P)).length+2-3)*2^4=_
  rw [←Nat.pow_succ',←Nat.pow_add,Rotor.Front.Pair.Compass.Queue.length,field P hP,
    show (table P).size=8 from rfl]
  congr 1
  omega

theorem common (P : Word) (hP : 0<P.length) : (panel (table P)).P%35=11 := by
  rw [ticks P hP,Nat.pow_add,Nat.mul_mod,twelve (show 192*P.length%12=0 by omega)]

theorem scaled (P : Word) (hP : 0<P.length) (n : Nat) :
    ((panel (table P)).P*n)%35=11*n%35 := by
  rw [Nat.mul_mod,common P hP,←show 11%35=11 from rfl,←Nat.mul_mod]

end Rule30.TrackChime
