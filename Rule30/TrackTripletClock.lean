import Rule30.TrackTripletPair

namespace Rule30.TrackTriplet
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line cursor)
open ForwardLoom.Spur
open TrackClock
open Latch (table)
set_option Elab.async false

variable {P w u v : Word} {i j k d m n : Nat} {b : Bool} {H : Prop}

open TrackChime (twelve power weight bits next span value)
abbrev init (w : Word) := Weave.input w
abbrev seed (P w : Word) := (code (table P)).row (init w)
abbrev arm (P w : Word) := Walker.hands (table P) (init w).length (seed P w)
abbrev samples (P w : Word) := Walker.signal (table P) (init w).length (seed P w)

/-- The actual moving read time in panel units. -/
def moment (P w : Word) (k : Nat) := (arm P w k).elapsed+skip (3*k) false
def first (w : Word) := launch 0 (init w)
theorem physical (P w : Word) (k : Nat) :
    strobes (table P) (init w) k=(panel (table P)).P*moment P w k := rfl

theorem reads (P w : Word) (k : Nat) :
    samples P w k=run (seed P w) ((panel (table P)).P*moment P w k)
      (Walker.site (table P) (init w).length (seed P w) k) := rfl

theorem later (P w : Word) (k : Nat) : moment P w k<moment P w (k+1) := by
  have h := increases (table P) (init w) k
  rw [physical,physical] at h
  exact Nat.lt_of_mul_lt_mul_left h

theorem advance (P w : Word) (k : Nat) :
    moment P w (k+1) = moment P w k +
      wait (table P) k (arm P w k).extent (samples P w k) := by
  have h := difference (table P) (init w).length (seed P w) k
  change (panel (table P)).P*moment P w (k+1)-(panel (table P)).P*moment P w k=_ at h
  rw [←Nat.mul_sub] at h
  have a := Nat.eq_of_mul_eq_mul_left ((panel (table P)).e.positive _) h
  rw [←show moment P w (k+1)-moment P w k=_ from a]
  have := later P w k
  omega

theorem aligned (P w : Word) (k : Nat) : (arm P w k).extent%12=0 := by
  induction k with
  | zero =>
    change (3*(Weave.input w).length)%12=0
    rw [Weave.length];omega
  | succ k ih =>
    change ((arm P w k).extent+3*(production (table P) (3*k) (samples P w k)).length)%12=0
    have := (rule P (phase (table P) (3*k))).1
    rw [production]
    split
    · omega
    · rw [List.length_nil];omega

theorem appmass (P : Word) (k : Nat) :
    body ((table P).rules (phase (table P) (3*k))) =
    body ((table P).rules (cursor (table P) k)) := by
  have h : phase (table P) (3*k)=cursor (table P) k := by
    apply Fin.ext
    change 3*k/3%8=k%8
    omega
  rw [h]

theorem board (P : Word) : widths (table P) =
    [34,34,22,22,34,3*(8*P.length+12)-2,0,0] := by
  have h : widths (table P)=((List.ofFn (table P).rules).map List.length).map (fun n=>3*n-2) := by
    simp only [widths,bits]
    rfl
  rw [h,Latch.lengths]
  rfl

theorem field (P : Word) :
    width (table P)=24*P.length+35 := by
  rw [Rotor.Front.Pair.Compass.Queue.width,board]
  simp only [List.foldr_cons,List.foldr_nil]
  simp only [show Nat.max=(Max.max : Nat → Nat → Nat) from rfl]
  omega

theorem ticks (P : Word) :
    (panel (table P)).P=2^(192*P.length+284) := by
  change 2*2^((data (table P)).length+2-3)*2^4=_
  rw [←Nat.pow_succ',←Nat.pow_add,Rotor.Front.Pair.Compass.Queue.length,field P,
    show (table P).size=8 from rfl]
  congr 1
  omega

theorem common (P : Word) : (panel (table P)).P%35=11 := by
  rw [ticks P,Nat.pow_add,Nat.mul_mod,twelve (show 192*P.length%12=0 by omega)]
  decide +kernel

theorem scaled (P : Word) (n : Nat) :
    ((panel (table P)).P*n)%35=11*n%35 := by
  rw [Nat.mul_mod,common P,←show 11%35=11 from rfl,←Nat.mul_mod]

end Rule30.TrackTriplet
