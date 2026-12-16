import Rule30.TrackClockLaunch
import Rule30.ForwardLoomTrioClock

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

abbrev table (P : Word) := Shape.table P
abbrev init (w : Word) := Weave.input w
abbrev seed (P w : Word) := (code (table P)).row (init w)
abbrev arm (P w : Word) := Walker.hands (table P) (init w).length (seed P w)
abbrev samples (P w : Word) := Walker.signal (table P) (init w).length (seed P w)

/-- The actual moving read time in panel units. -/
def moment (P w : Word) (k : Nat) := (arm P w k).elapsed+skip (3*k) false
def first (w : Word) := launch 0 (init w)
def tone (P w : Word) (k : Nat) := (first w + moment P w k)%35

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

theorem four (i : Fin (table P).size) : ((table P).rules i).length%4=0 := by
  have h := Shape.lengths P
  have a : ((table P).rules i).length ∈ (Shape.appendants P).map List.length :=
    List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩
  rw [h] at a
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  omega

theorem aligned (P w : Word) (k : Nat) : (arm P w k).extent%12=0 := by
  induction k with
  | zero =>
    change (3*(Weave.input w).length)%12=0
    rw [Weave.length];omega
  | succ k ih =>
    change ((arm P w k).extent+3*(production (table P) (3*k) (samples P w k)).length)%12=0
    have := four (P:=P) (phase (table P) (3*k))
    rw [production]
    split
    · omega
    · rw [List.length_nil];omega

theorem twelve (h : i%12=0) : 2^i%35=1 := by
  suffices a : ∀n,2^(12*n)%35=1 by rw [show i=12*(i/12) by omega,a]
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]

theorem power (k : Nat) : 2^(3*k)%35=2^(3*(k%8))%35 := by
  have a : (3*k-3*(k%8))%12=0 := by omega
  rw [show 3*k=3*(k%8)+(3*k-3*(k%8)) by omega,
      Nat.pow_add,Nat.mul_mod,twelve a,Nat.mul_one,Nat.mod_mod]

theorem appmass (P : Word) (k : Nat) :
    body ((table P).rules (phase (table P) (3*k))) =
    body ((table P).rules (cursor (table P) k)) := by
  have h : phase (table P) (3*k)=cursor (table P) k := by
    apply Fin.ext
    change 3*k/3%8=k%8
    omega
  rw [h]

end Rule30.TrackChime
