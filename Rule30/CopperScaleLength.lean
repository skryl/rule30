import Rule30.CopperVerseResult

/-! The length of a standard Mirror tape determines the unordered multiset of the two registers. Decode only the width, using the trailing and leading binary positions. -/
namespace Rule30.Copper.Scale
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (program)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open Track.Latch.Silence (front_pick selected_at)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

open Track.Mirror (tape packet)
def overhead (u w z : Word) := u.length+w.length+z.length
def multiplier (u : Word) := 2*u.length
def fixed := overhead Track.Mirror.lead Track.Mirror.middle Track.Mirror.rear
def block := multiplier (packet X)
def weight (r : Nat) := (r-fixed)/block+2

theorem combined (r u v w z g : Word) (m : Nat) (e : v.length=g.length*m)
    (d : r=u++v++w++v++z) :
    r.length=overhead u w z+multiplier g*m := by
  rw [d,List.length_append,List.length_append,List.length_append,List.length_append,
    e,overhead,multiplier,Nat.mul_assoc]
  omega

theorem runsLength (x y : Nat) : (Track.Mirror.runs x y).length=(packet X).length*(extra x+extra y) := by
  have d : (packet Y).length=(packet X).length := Track.Mirror.directed.1.symm
  rw [Track.Mirror.runs,Track.Mirror.pair,List.length_append,Track.Mirror.copy_length,
    Track.Mirror.copy_length,d,←Nat.mul_add]

theorem meter (x y : Nat) :
    (tape x y).length=overhead Track.Mirror.lead Track.Mirror.middle Track.Mirror.rear+
      multiplier (packet X)*(extra x+extra y) :=
  combined (tape x y) Track.Mirror.lead (Track.Mirror.runs x y) Track.Mirror.middle Track.Mirror.rear
    (packet X) (extra x+extra y) (runsLength x y) (Track.Mirror.form x y)

theorem estimate (r u w z g : Word) (x y : Nat) (h : 0<g.length)
    (d : r.length=overhead u w z+multiplier g*(extra x+extra y)) :
    (r.length-overhead u w z)/multiplier g+2=2^x+2^y := by
  have p : 0<multiplier g := Nat.mul_pos (by decide) h
  rw [d,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ p]
  have e := Nat.two_pow_pos x
  have f := Nat.two_pow_pos y
  unfold extra;omega

theorem width (x y : Nat) : weight (tape x y).length=2^x+2^y := by
  unfold weight fixed block
  exact estimate (tape x y) Track.Mirror.lead Track.Mirror.middle Track.Mirror.rear
    (packet X) x y Track.Mirror.width (meter x y)

def pair (n : Nat) :=
  let i := Gray.index (n-1)
  let j := n.log2
  if i=j then (j-1,j-1) else (i,j)
def parameters (r : Nat) := pair (weight r)

theorem distinct {a b : Nat} (h : a<b) : pair (2^a+2^b)=(a,b) := by
  have p := Nat.two_pow_pos a
  have t : 2^a<2^b := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:Nat))).mpr h
  have g : 2^a+2^b≠0 := by omega
  have s : (2^a+2^b).log2=b := by
    have e : b≤(2^a+2^b).log2 := (Nat.le_log2 g).mpr (by omega)
    have f : (2^a+2^b).log2<b+1 := (Nat.log2_lt g).mpr (by rw [Nat.pow_succ];omega)
    omega
  have d : Gray.index (2^a+2^b-1)=a := by
    apply Gray.selected (m:=2^(b-(a+1)))
    rw [Nat.sub_add_cancel (by omega),Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.add_comm,
      ←Nat.pow_succ,←Nat.pow_add,Nat.add_sub_of_le h]
  simp only [pair,s,d,if_neg (Nat.ne_of_lt h)]

theorem tie (a : Nat) : pair (2^a+2^a)=(a,a) := by
  have g : 2^(a+1)≠0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  have s : (2^(a+1)).log2=a+1 := by
    have e : a+1≤(2^(a+1)).log2 := (Nat.le_log2 g).mpr (Nat.le_refl _)
    have f : (2^(a+1)).log2<a+1+1 := (Nat.log2_lt g).mpr (by
      rw [Nat.pow_succ 2 (a+1)];have := Nat.two_pow_pos (a+1);omega)
    omega
  have d : Gray.index (2^(a+1)-1)=a+1 := by
    apply Gray.selected (m:=0)
    rw [Nat.sub_add_cancel (Nat.two_pow_pos _),Nat.mul_one]
  rw [show 2^a+2^a=2^(a+1) by rw [Nat.pow_succ];omega]
  simp only [pair,d,s,if_true,Nat.add_sub_cancel]

theorem decode (x y : Nat) : parameters (tape x y).length=(min x y,max x y) := by
  rw [parameters,width]
  rcases Nat.lt_trichotomy x y with h|rfl|h
  · rw [distinct h,Nat.min_eq_left (Nat.le_of_lt h),Nat.max_eq_right (Nat.le_of_lt h)]
  · rw [tie,Nat.min_self,Nat.max_self]
  rw [Nat.add_comm,distinct h,Nat.min_eq_right (Nat.le_of_lt h),Nat.max_eq_left (Nat.le_of_lt h)]

end Rule30.Copper.Scale
