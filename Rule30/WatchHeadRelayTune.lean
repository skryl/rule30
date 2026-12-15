import Rule30.WatchHeadRelaySchedule

/-!
A triangular compiler for tap values sampled at independently
specified times. Appending more bits cannot disturb an earlier
choice. Only the finite times and requested bits enter the compiler.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass
open Pulse (Word)
open HeadBeacon (status)
open Plan (Target)

def program (time : Nat → Nat) (data : Nat → Bool) : Nat → Word
  | 0 => []
  | k+1 =>
    let z := program time data k
    z++[status (z++[false]) k (time k) ^^ data k]

theorem extendsRight (u v : Word) (i t : Nat) (a : i<u.length) :
    status (u++v) i t=status u i t := by
  rw [←HeadBeacon.suffix (u++v),←HeadBeacon.suffix u,
    List.take_append_of_le_length a]

theorem contrary {u v : Word} (i t : Nat) (a : i<u.length) (b : i<v.length)
    (e : u.take i=v.take i) (h : u[i]≠v[i]) :
    status u i t≠status v i t := by
  have g := HeadBeacon.opposite (HeadBeacon.model u) (HeadBeacon.model v) t i a b e h
  rw [HeadBeacon.action _ _ _ _ a,HeadBeacon.action _ _ _ _ b,HeadBeacon.input _ _ _ _ a,
    HeadBeacon.input _ _ _ _ b,←HeadBeacon.statusAt _ _ _ a,←HeadBeacon.statusAt _ _ _ b] at g
  exact g

theorem choose (u : Word) (t : Nat) (b : Bool) :
    status (u++[status (u++[false]) u.length t ^^ b]) u.length t=b := by
  have g : status (u++[false]) u.length t≠status (u++[true]) u.length t :=
    contrary _ _ (by simp) (by simp) (by simp) (by simp)
  cases h : status (u++[false]) u.length t <;> cases b <;>
    simp_all only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true] <;>
    first | exact (Bool.not_eq_false _).mp (Ne.symm g) | exact (Bool.not_eq_true _).mp (Ne.symm g)

theorem programLength (time : Nat → Nat) (data : Nat → Bool) (n : Nat) :
    (program time data n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [program,ih]

theorem tuned (time : Nat → Nat) (data : Nat → Bool) (n i : Nat) (a : i<n) :
    status (program time data n) i (time i)=data i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [program]
    by_cases e : i=n
    · have h := choose (program time data n) (time n) (data n)
      rw [programLength] at h
      rw [e]
      exact h
    rw [extendsRight _ _ _ _ (by rw [programLength];omega)]
    exact ih (by omega)

def seek (m k : Nat) := Odometer.first (fun i => slot m i==k) m
def time (m k : Nat) := delay m (seek m k)+1
def data (p : Target) (k : Nat) :=
  if seek (length p) k<length p then bit p (seek (length p) k) else false
def track (p : Target) := program (time (length p)) (data p) (capacity (length p))

theorem find {m i : Nat} (a : i<m) : seek m (slot m i)=i := by
  apply Tally.found (Nat.le_of_lt a)
  · simp
  intro j l
  simp [Nat.ne_of_lt (ordered l a)]

theorem trackLength (p : Target) : (track p).length=capacity (length p) := programLength ..

theorem instruction (p : Target) (i : Nat) (a : i<length p) :
    status (track p) (slot (length p) i) (delay (length p) i+1)=bit p i := by
  have h := tuned (time (length p)) (data p) _ _ (selected a).1
  simp only [track,time,data,find a,if_pos a] at h ⊢
  exact h

end Rule30.HeadRelay
