import Rule30.TrackLyricWestProbeTapsPointer

/-! Two sites in the outward scan matter for the next wait. The
first eligible odd digit marks its input address. The last one
below the high sentinel marks the end address. -/
namespace Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Stretch (exponent dyadic)
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 1500

/-- Proof coordinates only. The scanner sees one pulse and the
anchor, and is specialized to its fixed source program. -/
structure Visit (p : CTS.Program) (s m : Nat) where
  w : Word
  v : Word
  k : Nat
  n : Nat
  h : Nat
  H : Nat
  a : Bool
  age : s=3*H
  late : 2^m≤s
  form : H=2^m+(2^exponent p*h+1)
  rank : h=Queue.body w+1+scale k v
  live : Probe.read h=some a
  pos : 0<k
  more : k<n
  room : exponent p+3*n+3≤m
  lower : 8^n<2*h
  upper : h<8^n

variable {p : CTS.Program} {s m i j : Nat}

def Visit.head (y : Visit p s m) := exponent p+3*y.k
def Visit.last (y : Visit p s m) := exponent p+3*y.n-1

def seek (p : CTS.Program) (s i : Nat) :=
  candidate (indexAt p i) && field s i
def seen (p : CTS.Program) (s : Nat) : Nat → Bool
  | 0 => false
  | i+1 => seen p s i || seek p s i
def first (p : CTS.Program) (s i : Nat) :=
  seek p s i && !seen p s i

variable (y : Visit p s m)

theorem spacing : y.head+2≤y.last ∧ y.last+4≤m ∧ y.head+3<m := by
  have := y.more
  have := y.room
  unfold Visit.head Visit.last
  omega

theorem markHead (l : i≤y.head) : seek p s i=true ↔ i=y.head := by
  have q := spacing y
  have a := y.pos
  unfold Visit.head at l q ⊢
  rw [seek,Bool.and_eq_true,marks]
  constructor
  · rintro ⟨⟨k,b,e⟩,g⟩
    rw [digit y.age y.late y.form (dyadic p).2 (by omega) (by omega),
      show i-exponent p=3*k by omega,oddBit y.rank (by omega) b] at g
    omega
  intro e
  refine ⟨⟨_,a,e⟩,?_⟩
  rw [digit y.age y.late y.form (dyadic p).2 (by omega) (by omega),
    show i-exponent p=3*y.k by omega,oddBit y.rank (Nat.le_refl _) a]

theorem passed (i : Nat) : seen p s i=true ↔ y.head<i := by
  induction i with
  | zero => simp [seen]
  | succ i ih =>
    rw [seen,Bool.or_eq_true,ih]
    by_cases g : i≤y.head
    · rw [markHead y g];omega
    omega

theorem uniqueHead (i : Nat) : first p s i=true ↔ i=y.head := by
  rw [first,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,passed y]
  by_cases l : i≤y.head
  · rw [markHead y l];omega
  omega

theorem highPlace : y.h.log2=3*y.n-1 := by
  have a : 2^(3*y.n)=8^y.n := by rw [Nat.pow_mul]
  have b := y.lower
  have c := y.upper
  have d := y.more
  have k : 2^(3*y.n)=2*2^(3*y.n-1) := by
    rw [←Nat.pow_succ',show Nat.succ (3*y.n-1)=3*y.n by omega]
  exact logarithm _ (by omega) (by omega)

theorem topDigit : field s y.last=true := by
  have l := spacing y
  have m := y.more
  have n : y.last-exponent p=3*y.n-1 := by unfold Visit.last;omega
  rw [digit y.age y.late y.form (dyadic p).2 (by unfold Visit.last;omega) (by omega),
    n,←highPlace y]
  have q : 0<y.h := by have := y.lower;have := Nat.pow_pos (n:=y.n) (by decide : 0<8);omega
  have a := (Nat.le_log2 (Nat.ne_of_gt q)).mp (Nat.le_refl _)
  have b : y.h<2^(y.h.log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ'] at b
  have c := Nat.two_pow_pos y.h.log2
  have e : y.h/2^y.h.log2=1 := by
    have u := (Nat.div_lt_iff_lt_mul c).mpr b
    have z := (Nat.le_div_iff_mul_le c).mpr (by rw [Nat.one_mul];exact a : 1*2^y.h.log2≤y.h)
    omega
  rw [Nat.testBit_to_div_mod,e];rfl

theorem aboveTop (l : y.last<i) (b : i<m) : field s i=false := by
  unfold Visit.last at l
  rw [digit y.age y.late y.form (dyadic p).2 (by omega) b]
  apply Nat.testBit_lt_two_pow
  have h : 2^(3*y.n)=8^y.n := by rw [Nat.pow_mul]
  exact Nat.lt_of_lt_of_le (by rw [h];exact y.upper)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3*y.n≤i-exponent p))

end Rule30.TrackLyric.West.Probe.Sync.Relay.Grid.Ripple
