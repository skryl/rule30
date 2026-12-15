import Rule30.CompassWinchOrigin

/-!
A coast never brings a pair back to the moving source. Instead the
marker circuit alone performs a west approach, driven by the stored lag.
The pair keeps moving right on its actual two rays.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (budget)
open Trestle (period tint)
open Trident (Bank west)

inductive Build : Int → Bank → Nat → Bank → Prop
  | stop {v} : Build 0 v 0 v
  | more {x : Int} {v t w} : x≠0 → Build (x-1) (west v) t w → Build x v (t+1) w

def Fold (v : Bank) (t : Nat) (w : Bank) :=
  if v.high then Home v.x t ∧ w=⟨t,v.y+t,0,v.shade,false⟩
  else t=0 ∧ w=v

def Reset (d h : Nat) (t : Nat) (w : Bank) :=
  ∃ i j v, Build h (Trident.initial d) i v ∧ Fold v j w ∧ t=budget d 1+i+j

variable {x : Int} {v w z : Bank} {d i j k h : Nat}

theorem Build.unique (f : Build x v i w) (g : Build x v j z) : i=j ∧ w=z := by
  induction f generalizing j z with
  | stop =>
    cases g with
    | stop => exact ⟨rfl,rfl⟩
    | more h _ => exact False.elim (h rfl)
  | more h _ ih =>
    cases g with
    | stop => exact False.elim (h rfl)
    | more _ g =>
      obtain ⟨rfl,rfl⟩ := ih g
      exact ⟨rfl,rfl⟩

theorem Build.snoc (f : Build x v i w) : Build (x+1) v (i+1) (west w) := by
  have p : x=↑i := by
    induction f with
    | stop => rfl
    | more _ _ ih => omega
  induction f with
  | stop => exact .more (by decide) .stop
  | @more x v i w _ _ ih =>
    refine .more (by omega) ?_
    have t := ih (by omega)
    rwa [show x+1-1=x-1+1 by omega]

theorem Fold.unique (f : Fold v i w) (g : Fold v j z) : i=j ∧ w=z := by
  unfold Fold at f g
  split at f <;> rename_i h
  · rw [if_pos h] at g
    obtain rfl := f.1.unique g.1
    exact ⟨rfl,f.2.trans g.2.symm⟩
  rw [if_neg h] at g
  exact ⟨f.1.trans g.1.symm,f.2.trans g.2.symm⟩

theorem Reset.unique (f : Reset d h i w) (g : Reset d h j z) : i=j ∧ w=z := by
  obtain ⟨_,_,_,l,q,rfl⟩ := f
  obtain ⟨_,_,_,m,t,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := l.unique m
  obtain ⟨rfl,rfl⟩ := q.unique t
  exact ⟨rfl,rfl⟩

def position (d j h : Nat) (b : Bool) : Bank :=
  ⟨(period d j:Int)-h,if b then 2*(h:Int)-period d j else h,0,tint j,b⟩

theorem high (d j h : Nat) (b : Bool) (e : h+1=period d j) :
    west (position d j h b)=position d (j+1) (h+1) true := by
  have f : (period d j:Int)-h-1=0 := by omega
  cases b <;> simp [position,west,f,Trestle.nextPeriod,Trestle.nextTint] <;> omega

theorem low (d j h : Nat) (b : Bool) (e : h+1<period d j) :
    west (position d j h b)=position d j (h+1) b := by
  have f : (period d j:Int)-h-1≠0 := by omega
  cases b <;> simp [position,west,f] <;> omega


theorem build (q : h<period d k) :
    ∃ j b, j≤k ∧ h<period d j ∧ (b=true → period d j≤2*h) ∧
      Build h (Trident.initial d) h (position d j h b) := by
  induction h with
  | zero =>
    refine ⟨0,false,Nat.zero_le _,Trestle.positive d 0,by simp,?_⟩
    rw [show position d 0 0 false=Trident.initial d by
      simp [position,Trident.initial,tint,period]]
    exact .stop
  | succ h ih =>
    obtain ⟨j,b,u,v,y,z⟩ := ih (by omega)
    by_cases a : h+1=period d j
    · have c : j<k := by
        by_cases f : j=k
        · rw [f] at a;omega
        omega
      refine ⟨j+1,true,c,by rw [Trestle.nextPeriod];omega,
        by rw [Trestle.nextPeriod];omega,?_⟩
      rw [←high d j h b a,Int.ofNat_succ]
      exact z.snoc
    refine ⟨j,b,u,by omega,fun e => Nat.le_trans (y e) (by omega),?_⟩
    rw [←low d j h b (by omega),Int.ofNat_succ]
    exact z.snoc

theorem reset (q : h<period d k) :
    ∃ j t, j≤k ∧ h<period d j ∧ t≤budget d 1+2*h ∧ Reset d h t (settled d j h) := by
  obtain ⟨j,b,u,v,y,z⟩ := build q
  cases b with
  | false =>
    exact ⟨j,_,u,v,show budget d 1+h+0≤budget d 1+2*h by omega,
      h,0,_,z,⟨rfl,rfl⟩,rfl⟩
  | true =>
    have g := y rfl
    refine ⟨j,budget d 1+h+(period d j-h),u,v,by omega,h,_,_,z,?_,rfl⟩
    simp [Fold,position,shape,reaches]
    omega

end Rule30.Rotor.Front.Pair.Compass.Winch
