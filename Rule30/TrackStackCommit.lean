import Rule30.TrackStackTiming

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

def Commit (L : Line) (c n : Nat) (w : Word) (a : Nat) :=
  if w=[] then a=c else Wait L c n (body w) a

variable {u v w : Word} {L : Line} {c a m j n F : Nat}

theorem Commit.unique (x : Commit L c n w a) (y : Commit L c n w m) : a=m := by
  unfold Commit at x y
  split at x <;> rename_i e
  · rw [if_pos e] at y;omega
  rw [if_neg e] at y;exact x.unique y

theorem size (w : Word) : w.length≤body w := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons b v ih =>
    rw [List.length_cons,Queue.body];omega

theorem ample (n : Nat) : n+1≤8^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ];omega

/-- The allocation message traverses the survivor and the
new word at one site per tick. Even the furthest place is
installed before the command resumes at the root. -/
theorem install (g : Stride L c F) (z : w≠[]) (x : Commit L c n w a)
    (start k : Nat) :
    atSite start k c+n+w.length≤atSite start k a := by
  have b := size w
  have f := g.gap
  have r := List.length_pos_iff.mpr z
  have q := Nat.mul_le_mul_right (body w) (ample n)
  rw [Nat.succ_mul] at q
  have y := Nat.mul_le_mul_left n (show 1≤body w by omega)
  rw [Nat.mul_one] at y
  have o := Nat.mul_le_mul_right (8^n*body w) (show 1≤F by omega)
  rw [Nat.one_mul] at o
  rw [Commit,if_neg z,wait g (by omega)] at x
  unfold atSite;omega

theorem complete (g : Regular L u j c) (p : 0<j)
    (e : epoch u+c=launch j v) :
    Commit L c v.length w a ↔ epoch u+a=launch j (v++w) := by
  have y := Queue.aligned j v
  rw [←e] at y
  by_cases z : w=[]
  · rw [Commit,if_pos z,z,List.append_nil,←e];omega
  have l := Nat.lt_of_lt_of_le (List.length_pos_iff.mpr z) (size w)
  rw [Commit,if_neg z,wait (stride g y p) l,octal,Queue.added,Queue.limit,Nat.pow_add,
    Nat.mul_assoc (2^j),←e];omega

end Rule30.TrackStack
