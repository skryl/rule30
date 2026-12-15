import Rule30.CompassDuoWrite

/-!
Main reads use a third hand which duplicates the positive width
in triple units on a one. It reaches the physical origin exactly
with the short countdown. A west step leaves a shared endpoint
on its very first tick.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Queue (budget)
open ForwardRhythm (Hit Read width)
open ForwardBounce (Desk)
open ForwardWitness (walk across bits)

def entry (m : Bool) (x : Int) := clock x (if m then 3*x else 0)

def seek (m : Bool) (x : Int) (t : Nat) :=
  clock x (if m then 3*x else if t=0 then 0 else 1)

def long (m : Bool) (x : Int) (t : Nat) : Bank :=
  ⟨x-t,8*t,if m then 3*x+21*t else 24*t⟩

def short (x : Int) (t : Nat) : Bank :=
  ⟨32*t,x-32*t,3*(x-32*t)⟩

def front (d : Nat) (m : Bool) (a : Desk) (x : Int) (e : Hit) (t : Nat) :=
  if t≤walk a e then seek m x t
  else if t≤across d a e then long m x (t-walk a e)
  else short e.clock (t-across d a e)

def length (d : Nat) (a : Desk) (e : Hit) := ForwardWitness.finish d a e

def atEnd (e : Hit) := decide (e.bit=some true)

def reset (e : Hit) (s : Bank) := if atEnd e then s.swap else s

variable {d n t : Nat} {m : Bool} {a : Desk} {e : Hit}

theorem start (d : Nat) (m : Bool) (a : Desk) (x : Int) (e : Hit) :
    front d m a x e 0=entry m x := by simp [front,entry,seek]

theorem final (f : Read d a (width d n) e) (m : Bool) :
    reset e (front d m a (width d n) e (length d a e))=entry (atEnd e) e.clock := by
  obtain ⟨k,l,q⟩ := lengths f
  have p := ForwardWitness.long_pos f
  have g := f
  obtain ⟨_,_,_,r⟩ := g
  split at r
  · have u : budget d e.short=0 := by rw [r.1,budget,Nat.mul_zero]
    have i : atEnd e=true := by simp [atEnd,r.2.2]
    rw [front,length,ForwardWitness.finish,u,Nat.add_zero,
      if_neg (by unfold across;omega),if_pos (Nat.le_refl _),across,Nat.add_sub_cancel_left]
    cases m <;> simp [reset,entry,i,long,Bank.swap,clock] <;> omega
  have i : atEnd e=false := by
    simp only [atEnd,r.2]
    split <;> decide
  have h : 0<e.short := by
    obtain ⟨_,j,y⟩ := ForwardWitness.timings f
    rw [y,if_neg (by assumption)]
    exact Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have w := ForwardWitness.shortTime f h
  have z := ForwardWitness.shortLength_eq d n
  rw [(ForwardWitness.timings f).2.1] at l
  have g := ForwardWitness.positive d (n+1)
  rw [front,length,ForwardWitness.finish,if_neg (by unfold across;omega),
    if_neg (by omega),Nat.add_sub_cancel_left]
  simp [reset,entry,i,short,clock,(ForwardWitness.timings f).2.1]
  omega

theorem double (f : Read d a (width d n) e) (m : Bool) (i : 0<t) (j : t≤length d a e) :
    twice d (front d m a (width d n) e t) ↔ t=length d a e ∧ 0<e.short := by
  obtain ⟨k,l,q⟩ := lengths f
  have g := ForwardWitness.positive d n
  have z : e.short=0 ↔ budget d e.short=0 := by
    constructor
    · intro h;rw [h,budget,Nat.mul_zero]
    intro h
    exact ForwardLocal.inject d (h.trans (by rw [budget,Nat.mul_zero]))
  unfold length ForwardWitness.finish at j ⊢
  rw [front]
  split
  · have b : safe d (seek m (width d n) t) := by
      cases m <;> simp [safe,away,clock,seek,Nat.ne_of_gt i] <;> omega
    exact iff_of_false (quiet b) (by unfold across;omega)
  split
  · have b : safe d (long m (width d n) (t-walk a e)) := by
      cases m <;> simp [safe,away,long] <;> omega
    exact iff_of_false (quiet b) (by omega)
  have p : 0<budget d e.short := by omega
  by_cases u : t=across d a e+budget d e.short
  · have r : e.clock-32*↑(t-across d a e)=0 := by omega
    rw [twice,short]
    simp only [r,Int.mul_zero,on]
    exact ⟨fun _ => ⟨u,by omega⟩,fun _ => .inr (.inr ⟨trivial,trivial⟩)⟩
  have b : safe d (short e.clock (t-across d a e)) := by
    simp only [safe,away,short]
    omega
  exact iff_of_false (quiet b) (fun x => u x.1)

end Rule30.Rotor.Front.Pair.Compass.Duo
