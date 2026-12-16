import Rule30.BeatWake
import Rule30.MovingReelSandDistance
import Rule30.ForwardLoomBraidRun

namespace Rule30.Coupler.Beat.Wake
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option Elab.async false

variable {x y : Row} {a b i j p q : Int} {n t : Nat}

/-! A nontrivial finite patch with any periodic east must leave
a mismatch with the clock no farther right than a speed-one ray. -/

open MovingReel.Sand (Difference)
open ForwardLoom.Braid (view view_run)

def East (x : Row) := ∃b p : Int,0<p ∧ ∀i≥b, x (i+p)=x i

theorem mult (h : ∀i≥b,x (i+p)=x i) (l : 0<p) (e : b≤i) (k : Nat) :
    x (i+↑k*p)=x i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,←Int.add_assoc]
    exact (h _ (by have := Int.mul_nonneg (by omega : 0≤(k:Int)) (by omega : 0≤p);omega)).trans ih

theorem repeats (h : Ready x a) (l : 0<p) (w : x=view x (80*p)) : x=clock a 0 := by
  funext i
  have v (j : Int) : x j=x (j-80*p) := by
    have u := congrFun w (j-80*p)
    rw [view,show 80*p+(j-80*p)=j by omega] at u
    exact u.symm
  suffices r : ∀k : Nat,∀j : Int,j≤a+2+↑k → x j=bit (j-a) by
    rw [clock,r (i-a).toNat i (by omega)]
    exact same (by omega)
  intro k
  induction k with
  | zero => exact fun j e=>h j (by omega)
  | succ k ih =>
    intro j e
    rw [v,ih _ (by omega)]
    exact same (by omega)

theorem upper (h : Ready x a) (c : East x) (w : x≠clock a 0) :
    ∃u : Int,∀t : Nat,∃j≤↑t+u, run x t j≠clock a t j := by
  obtain ⟨b,p,l,g⟩ := c
  have e : ∀j>b,x j=view x (80*p) j := by
    intro j m
    rw [view,Int.add_comm]
    exact (mult g l (by omega : b≤j) 80).symm
  obtain ⟨i,f⟩ := Difference.rightmost e (fun d=>w (repeats h l d))
  refine ⟨i+80*p,fun t=>?_⟩
  have r := (f.move t).1
  rw [view_run,view] at r
  by_cases s : run x t (i+t)=clock a t (i+t)
  · refine ⟨_,show 80*p+(i+t)≤↑t+(i+80*p) by omega,fun z=>r ?_⟩
    rw [s,z,clock,clock]
    exact same (by omega)
  exact ⟨_,by omega,s⟩

end Rule30.Coupler.Beat.Wake
