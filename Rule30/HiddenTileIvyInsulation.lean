import Rule30.HiddenTileIvyMask

/-! A complete stationary cut at site zero. Only the values of
site zero away from the three data samples matter to the sites
strictly west of it. This includes arbitrary sequences of values
at the three exceptional dates, without a schedule for those. -/
namespace Rule30.HiddenTile.Ivy
open Twig (Feed fill)
open Willow (Slot)
open Fir (view)

def reference (f : Feed) (t : Nat) (j : Int) :=
  run (fill (supply f 0) 0) t (probe+j)

structure Insulated (r : Nat → Row) (f : Feed) : Prop where
  base : ∀j,j<0 → r 0 j=reference f 0 j
  next : ∀t j,j<0 → r (t+1) j=Rule30.step (r t) j
  ambient : ∀t,r t 0≠reference f t 0 → sensitive (t%period)

variable {f : Feed} {r s : Nat → Row} {b : Nat → Slot} {t : Nat} {j : Int}

theorem reference.step (f : Feed) (t : Nat) (j : Int) :
    reference f (t+1) j=Rule30.step (reference f t) j := by
  rw [reference,run,Rule30.step,Rule30.step]
  simp only [reference,Int.add_assoc,Int.add_sub_assoc]

theorem reference.high (f : Feed) (a : sensitive (t%period)) :
    reference f t (-1)=true := by
  exact (initial f 0 0).mask a

theorem Insulated.west (h : Insulated r f) (t : Nat) (l : j<0) :
    r t j=reference f t j := by
  induction t generalizing j with
  | zero => exact h.base _ l
  | succ t ih =>
    rw [h.next _ _ l,reference.step,Rule30.step,Rule30.step,
      ih (j:=j-1) (by omega),ih l]
    by_cases q : j+1<0
    · rw [ih q]
    rw [show j= -1 by omega,show (-1:Int)+1=0 by decide]
    by_cases e : r t 0=reference f t 0
    · rw [e]
    rw [reference.high f (h.ambient t e)]
    simp [localRule]

theorem Insulated.same (h : Insulated r f) (g : Insulated s f) (t : Nat) (l : j<0) :
    r t j=s t j := (h.west _ l).trans (g.west _ l).symm

theorem Insulated.observer {α : Type} (h : Insulated r f) (g : Insulated s f)
    (read : (Nat → {j : Int // j<0} → Bool) → α) :
    read (fun t j => r t j.val)=read (fun t j => s t j.val) := by
  apply congrArg read
  funext t j
  exact h.same g _ j.property

theorem Schedule.ambient (h : Schedule s f 0 b) (q : ∀t,s t probe=r t 0) (t : Nat)
    (u : r t 0≠reference f t 0) : sensitive (t%period) := by
  have e := Nat.mod_lt t (show 0<period by decide)
  obtain ⟨v,g,z⟩ := h (t/period)
  obtain ⟨w,a,y⟩ := (initial f 0 0).schedule (t/period)
  have l := z _ e
  have p := y _ e
  rw [Nat.div_add_mod] at l p
  rw [←q,l,reference,Int.add_zero,p] at u
  have m := (g.diff a e).mp u
  unfold differs at m
  unfold sensitive
  omega

end Rule30.HiddenTile.Ivy
