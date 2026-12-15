import Rule30.CompassDuoReturn

/-!
Ordinary survey reads have an active and a spare clock. Keep the
third displacement positive, moving it only on east ticks. The
extra nine units on the first long comparison account for the
duplicate already held on entry.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Axle (Scan Probe)
open Queue (budget)
open ForwardRhythm (Hit Read unit width)
open ForwardBounce (Desk coast)
open ForwardLocal (now)
open ForwardWitness (walk across finish timings shortTime)

def clock (x z : Int) : Bank := ⟨x,0,z⟩

variable {d n L R : Nat} {x z v : Int} {a : Desk} {e : Hit}

theorem lengths (h : Read d a (width d n) e) :
    width d n=↑(budget d e.long) ∧ e.clock=8*width d n ∧
    (budget d e.short=0 ∨ 32*↑(budget d e.short)=e.clock) := by
  obtain ⟨i,j,k⟩ := timings h
  obtain ⟨q,l⟩ := ForwardWitness.longLength_eq d n
  rw [i,j]
  refine ⟨q.symm,by rw [←l,q],?_⟩
  split at k
  · left;rw [k,budget,Nat.mul_zero]
  right
  rw [k]
  exact ForwardWitness.shortLength_eq d n

theorem transfer (d : Nat) (p : 0<x) (h : 0<z) (r : x=↑L) (u : 0≤v) (q : v≤105)
    (w : R=0 ∨ 32*↑R=8*x) :
    Path d (clock x z) (L+R) (clock (8*x) (z+v*L+96*R)) := by
  have i : Path d (clock x z) L ⟨0,8*x,z+v*L⟩ := by
    refine .leg ⟨-1,8,v⟩ (by apply normal <;> simp <;> omega) ?_ ?_
    · intro t k
      have := Int.mul_nonneg u (show 0≤(t:Int) by omega)
      simp only [shift,clock,safe,away]
      omega
    simp only [shift,clock,Bank.mk.injEq,true_and,and_true]
    omega
  rcases w with rfl|w
  · simpa using i.swap
  have j : Path d (clock (8*x) (z+v*L)) R ⟨0,8*x,z+v*L+96*R⟩ := by
    refine .leg ⟨-32,32,96⟩ (by apply normal <;> decide) ?_ ?_
    · intro t k
      have := Int.mul_nonneg u (show 0≤(L:Int) by omega)
      simp only [shift,clock,safe,away]
      omega
    simp only [shift,clock,Bank.mk.injEq,true_and,and_true]
    omega
  exact i.swap.thenDo j.swap

theorem read (h : Read d a (width d n) e) (g : 0<z) (r : 0≤v) (u : v≤9) :
    Path d (clock (width d n) z) (ForwardWitness.finish d a e)
      (clock e.clock (z+96*↑(budget d (e.long+e.short))+v*↑(budget d e.long))) := by
  have l := ForwardWitness.positive d n
  have j := still (d:=d) (a:=clock (width d n) z) (walk a e)
    (by simp only [clock,safe,away];omega)
  obtain ⟨k,m,p⟩ := lengths h
  rw [m] at p
  have f := transfer d l g k (v:=96+v) (by omega) (by omega) p
  rw [m,ForwardDuet.times,show z+96*↑(budget d e.long+budget d e.short)+v*↑(budget d e.long)=
      z+(96+v)*↑(budget d e.long)+96*↑(budget d e.short) by rw [Int.add_mul 96];omega]
  exact j.trans f (by unfold ForwardWitness.finish across;omega)

end Rule30.Rotor.Front.Pair.Compass.Duo
