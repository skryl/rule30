import Rule30.CopperGuardFarRelease

/-! Any one sound early report implies a uniform bound for
all Wickets, even those with arbitrary infinite eastern tails. -/
namespace Rule30.Copper.GuardFar
open Rotor.Front.Pair.Compass.Queue.Flare
open Coupler.Wicket (Ready Low FirstLow Gate fire before)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 430000
open Coupler.Wicket (veto inhibited firstLow)
open Coupler.Wicket.Compact (Survives width transfer limit Same)
open Center.Reverse (word)
open Mill (slide slideRun slideWord)

variable {f : Test} {x E : Row} {q a : Int} {t : Nat}

def Safe (E : Row) (q : Int) (f : Test) :=
  ∀x a, Input E q x a → ∀t, f x t → ∃k, 11*k≤t ∧ Low x a k

def Complete (E : Row) (q : Int) (f : Test) :=
  ∀x a, Input E q x a → (∃k, Low x a k) → ∃t, f x t

def Deadline (t : Nat) :=
  ∀x a, Ready x a → ∃k, 11*k≤t ∧ FirstLow x a k

theorem forced (o : Observable f) (s : Safe E q f) (e : Tail E x) (g : f x t) :
    Deadline t := by
  obtain ⟨i,r⟩ := o x t g
  intro z b h
  have v : ∃k,11*k≤t ∧ Low z b k := by
    apply Classical.byContradiction
    intro c
    have u : Quiet z b t := ⟨h,fun j l p => c ⟨j,l,p⟩⟩
    obtain ⟨y,d,m,w,a⟩ := mirror e u q i
    obtain ⟨j,l,p⟩ := s y d m t (r y a)
    exact w.2 j l p
  obtain ⟨k,l,p⟩ := v
  obtain ⟨j,b⟩ := firstLow (x:=z) (a:=b) ⟨k,p⟩
  have : j≤k := Nat.le_of_not_gt (fun u => b.2 k u p)
  exact ⟨j,by omega,b⟩

theorem demo (E : Row) (q : Int) : Input E q (plant q E) q :=
  ⟨(release q E).1,Int.le_refl _,rfl,sameEast ⟨0,fun _ _ => rfl⟩ (i:=q+6) (fun _ => east q E)⟩

theorem iffDeadline (E : Row) (q : Int) :
    (∃f,Observable f ∧ Safe E q f ∧ Complete E q f) ↔ ∃t,Deadline t := by
  constructor
  · rintro ⟨f,o,s,c⟩
    have g := demo E q
    obtain ⟨t,h⟩ := c _ _ g ⟨0,(release q E).2.1⟩
    exact ⟨t,forced o s g.2.2.2 h⟩
  rintro ⟨t,h⟩
  refine ⟨fun _ u => u=t,fun _ _ e => ⟨0,fun _ _ => e⟩,?_,fun _ _ _ _ => ⟨t,rfl⟩⟩
  rintro x a e _ rfl
  obtain ⟨k,l,p⟩ := h _ _ e.1
  exact ⟨k,l,p.1⟩

end Rule30.Copper.GuardFar
