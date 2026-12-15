import Rule30.WatchHeadRelayFetch

/-!
The control slot is a low binary residue of the measured width.
Those finitely many bits can be cleared to recover the padded
five-bit layout. The residue lookup is independent of every
program entry and every input symbol.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Plan (Target)
open HeadBeacon (fields)

def header (m : Nat) := HeadBeacon.half (capacity m)
def ruler (m : Nat) (x : Row) (B : Nat) := (Span.width x B-depth m)/2
def clear (m N : Nat) := N-N%header m
def index (m N : Nat) := Odometer.first (fun i => delay m i==N%header m) m
def laterOffset (m N : Nat) := offset m (index m N+1)
def origin (p : Target) (u : Word) (j : Nat) := power p u+5*j
def base (p : Target) (u : Word) (j : Nat) (w : Word) :=
  fields (HeadBeacon.order (payload p u).length) (origin p u j) w

theorem padding (p : Target) (u : Word) (j : Nat) :
    HeadBeacon.order (payload p u).length<origin p u j := by
  have := sufficient p u
  unfold origin;omega

theorem shifted (p : Target) (u : Word) (j : Nat) :
    cadence p u*HeadRom.scale j=2^origin p u j := by
  rw [two,HeadRom.scale,←Nat.pow_add];rfl

theorem measured (p : Target) (u : Word) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (row p u j w) B) :
    ruler (length p) (row p u j w) B=base p u j w+offset (length p) j := by
  have e := edgeAt p u (unit p) (age p u j (HeadRom.launch j w))
  let R := depth (length p)+2*(HeadBeacon.half (payload p u).length+
      cadence p u*HeadRom.launch j w+offset (length p) j)
  have g : edge p u (age p u j (HeadRom.launch j w))= -↑R-2 := by
    unfold edge HeadBeacon.tip age R HeadBeacon.gap;omega
  rw [g] at e
  rw [ruler,Span.measure h e,base,fields,←shifted,Nat.mul_assoc,←HeadRom.launch]
  unfold R HeadBeacon.half
  omega

theorem divides (p : Target) (u : Word) (j : Nat) (w : Word) :
    header (length p) ∣ base p u j w := by
  rw [base,fields]
  have l := granularity p u
  exact Nat.dvd_add
    (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ (Nat.le_trans l
      (Nat.le_of_lt (padding p u j)))) _) (Nat.pow_dvd_pow _ l)

theorem residueAt (p : Target) (u : Word) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (row p u j w) B) :
    ruler (length p) (row p u j w) B%header (length p)=offset (length p) j := by
  rw [measured _ _ _ _ h,Nat.add_mod,Nat.mod_eq_zero_of_dvd (divides p u j w),
    Nat.zero_add,Nat.mod_mod]
  exact Nat.mod_eq_of_lt (limit (live p) _)

theorem normalized (p : Target) (u : Word) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (row p u j w) B) :
    clear (length p) (ruler (length p) (row p u j w) B)=base p u j w := by
  rw [clear,residueAt _ _ _ _ h,measured _ _ _ _ h,Nat.add_sub_cancel]

theorem current (p : Target) (u : Word) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (row p u j w) B) :
    index (length p) (ruler (length p) (row p u j w) B)=j%length p := by
  rw [index,residueAt _ _ _ _ h,offset]
  apply Tally.found (Nat.le_of_lt (Nat.mod_lt j (live p)))
  · simp
  intro i l
  simp [Nat.ne_of_lt (later l (Nat.mod_lt j (live p)))]

theorem successor (p : Target) (u : Word) (j : Nat) (w : Word)
    {B : Nat} (h : Span.covers (row p u j w) B) :
    laterOffset (length p) (ruler (length p) (row p u j w) B)=offset (length p) (j+1) := by
  rw [laterOffset,current _ _ _ _ h,offset,Nat.mod_add_mod];rfl

end Rule30.HeadRelay
