import Rule30.QueueDialRippleHistory

/-! Forward each accepted arrival to the adjacent station on the
next ordinary tick. The passed pulses retain their actual color.
No artificial pulse train is supplied. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
open Pulse (Word)
open Gong (release)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

def through (q : Nat) (f : Stream) : Stream
  | 0 => none
  | t+1 => if pass q (f t) (history f t).second then f t else none

def layer (x : Row) : Nat → Stream
  | 0 => input x
  | q+1 => through q (layer x q)

theorem twice (q a : Nat) :
    date q (2*a)+1=date (q+1) a ∧ label q (2*a)=label (q+1) a := by
  unfold date label;rw [Nat.pow_succ,Nat.mul_assoc];exact ⟨by omega,rfl⟩

theorem forwards {q : Nat} {f : Stream} (g : valid q f) :
    valid (q+1) (through q f) := by
  intro t c
  cases t with
  | zero =>
    rw [through]
    refine iff_of_false (by simp) ?_
    rintro ⟨a,_,l,_⟩;unfold date at l;omega
  | succ t =>
    rw [through]
    constructor
    · split
      · next h =>
        intro y
        obtain ⟨a,p,rfl,m⟩ := (g _ _).mp y
        rw [current g,memory g] at h
        have z := (gate q a p).mp h
        have k := twice q (a/2)
        rw [show 2*(a/2)=a by omega] at k
        exact ⟨a/2,by omega,k.1,k.2.symm.trans m⟩
      simp
    rintro ⟨a,p,h,y⟩
    have e : t=date q (2*a) := Nat.succ.inj (h.trans (twice q a).1.symm)
    rw [e,current g,memory g]
    exact (if_pos ((gate q (2*a) (by omega)).mpr (by omega))).trans ((twice q a).2.trans y)

theorem network (q : Nat) : valid q (layer root q) := by
  induction q with
  | zero => exact inputOK
  | succ q ih => exact forwards ih

theorem extent (q t c : Nat) (g : layer root q t=some c) :
    q+6*2^q≤t := by
  obtain ⟨a,p,rfl,_⟩ := (network q t c).mp g
  have : ¬date q a<date q 1 := by rw [order];omega
  simp only [date,Nat.mul_one] at this ⊢;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Ripple
