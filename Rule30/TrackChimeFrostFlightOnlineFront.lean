import Rule30.TrackChimeFrostFlightCursor

/-! Read the first, second, and third front arrivals. For the first
command these are consecutive launches. Subsequently count every
fourth arrival at the remembered depth. -/
namespace Rule30.TrackChime.Frost.Flight.Online
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

abbrev Mark := Option Nat

def marker : Nat → Mark
  | 0 => none
  | i+1 => some (depth (3*i+1))

def skip (x : Row) (q : Mark) (n m : Nat) :=
  match q with
  | none => m=n+1
  | some s => waitFor x s n 4 m

structure Triple (x : Row) (q : Mark) (n b c s r : Nat) : Prop where
  first : breaks x n s
  one : skip x q n b
  two : skip x q b c
  last : breaks x c r

def compare (s r : Nat) : Option Bool :=
  if s=r then none else some (decide (r<s))

def revised (s r : Nat) : Mark := some (min s r)

def At (w : Word) (i : Nat) (u : Word) (n : Nat) :=
  age w+n=Snap.beginTime (unitAt i) u

theorem frequency (w : Word) (i n : Nat) (e : unitAt i ∣ age w+n) (m : Nat) :
    skip (seed w) (marker i) n m ↔ m=n+unitAt i := by
  cases i with
  | zero => rfl
  | succ i =>
    have a : unitAt (i+1)=4*2^(3*i+1) := by
      rw [unitAt,show 3*(i+1)=2+(3*i+1) by omega,Nat.pow_add]
    have b : 2^(3*i+1) ∣ age w+n := by
      rw [a] at e
      exact Nat.dvd_trans (Nat.dvd_mul_left _ _) e
    have g := (clocked w (3*i+1) n 4 ((through _ _ _).mpr b)).1
    rw [a]
    exact ⟨fun l => waitUnique l g,fun y => by rw [y];exact g⟩

theorem apart (w : Word) (i : Nat) (u : Word) (n : Nat) (g : At w i u n)
    (b c : Nat) : (skip (seed w) (marker i) n b ∧ skip (seed w) (marker i) b c) ↔
      b=n+unitAt i ∧ c=n+unitAt i+unitAt i := by
  have v : unitAt i ∣ age w+n := by rw [g,Snap.beginTime];exact Nat.dvd_mul_left _ _
  rw [frequency _ _ _ v]
  apply and_congr_right
  intro h
  rw [h,frequency _ _ _ (by rw [←Nat.add_assoc];exact Nat.dvd_add v (Nat.dvd_refl _))]

theorem meet (w : Word) (i : Nat) (u : Word) (n : Nat) (g : At w i u n) :
    ∃b c s r,Triple (seed w) (marker i) n b c s r := by
  obtain ⟨s,_,_,_,f⟩ := stamp w n
  obtain ⟨r,_,_,_,z⟩ := stamp w (n+unitAt i+unitAt i)
  have h := (apart _ _ _ _ g _ _).mpr ⟨rfl,rfl⟩
  exact ⟨_,_,_,_,(f _).2.mpr rfl,h.1,h.2,(z _).2.mpr rfl⟩

theorem gap (w : Word) (i : Nat) (u : Word) (n : Nat) (g : At w i u n)
    {b c s r : Nat} (h : Triple (seed w) (marker i) n b c s r) :
    b=n+unitAt i ∧ c=n+unitAt i+unitAt i :=
  (apart _ _ _ _ g _ _).mp ⟨h.one,h.two⟩

theorem value (w : Word) (n : Nat) (i k a : Nat) (e : age w+n=2^(3*i+k)*a)
    (l : a%2=1) {s : Nat} (h : breaks (seed w) n s) : s=depth (3*i+k) := by
  rw [seed,moveBreak,e,failureAt _ _ _ l] at h
  exact h

end Rule30.TrackChime.Frost.Flight.Online
