import Rule30.CouplerDualLaunch
import Rule30.CouplerDualRead

/-! The existence of a permanent quiet gate is equivalent to the
existence of arbitrarily deep preimages of one periodic ternary word. -/
namespace Rule30.Coupler.Wicket.Dual
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x : Row} {a : Int} {t n m k : Nat}

open Compact (Forever Survives)
variable {s : Tape}

def Limit := ∀n,∃s,layers s n=target
def Closed (S : Tape → Prop) := ∀s,S s → ∃v,S v ∧ pass v=s

theorem sound (h : Triangle n s) (e : 11*(k+1)≤n) (a : Int) :
    Survives (run (seed a n s) 11) a k :=
  read (base a n s) (fun _ u => printed h a u) e

theorem enough (h : Deep) (a : Int) : Forever a := by
  apply (Compact.compact a).mp
  intro k
  obtain ⟨s,f⟩ := h (11*(k+1))
  exact ⟨_,sound f (Nat.le_refl _) a⟩

theorem complete (g : Ready x a) (h : ∀k,¬Low x a k) : trace x a=target := by
  funext t
  exact written (k:=t+1) ⟨g,fun j _ => h j⟩ t (by omega)

theorem preimages (h : Forever a) : Limit := by
  obtain ⟨x,g,e⟩ := h
  exact fun n => ⟨trace x (a+↑n),(natural x a n).trans (complete g e)⟩

theorem finite (h : Limit) : Deep := by
  intro n
  obtain ⟨s,f⟩ := h n
  exact ⟨s,fun t _ => congrFun f t⟩

theorem criterion (a : Int) : Forever a ↔ Deep :=
  ⟨fun h => finite (preimages h),fun h => enough h a⟩

theorem limitCriterion (a : Int) : Forever a ↔ Limit :=
  ⟨preimages,fun h => enough (finite h) a⟩

theorem iterate {S : Tape → Prop} (r : Closed S) (u : S s) (n : Nat) :
    ∃v,layers v n=s := by
  induction n generalizing s with
  | zero => exact ⟨s,rfl⟩
  | succ n ih =>
    obtain ⟨v,h,f⟩ := r s u
    obtain ⟨w,e⟩ := ih h
    exact ⟨w,by rw [layers,e,f]⟩

theorem invariant (a : Int) : Forever a ↔ ∃S,S target ∧ Closed S := by
  constructor
  · rintro ⟨x,g,h⟩
    refine ⟨fun v => ∃i,trace x i=v,⟨a,complete g h⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨trace x (i+1),⟨_,rfl⟩,western x i⟩
  rintro ⟨S,h,f⟩
  exact (limitCriterion a).mpr (iterate f h)

theorem missing (d : ¬∃s,Triangle n s) (g : Ready x a) (e : n≤11*k) :
    ∃j,j<k ∧ FirstLow x a j := by
  have r : ∃j,j<k ∧ Low x a j := by
    apply Classical.byContradiction
    intro u
    have h : Survives x a k := ⟨g,fun i l v => u ⟨i,l,v⟩⟩
    apply d
    refine ⟨trace x (a+↑n),?_⟩
    intro t z
    rw [natural,written h _ (by omega)]
  obtain ⟨j,l,v⟩ := r
  obtain ⟨i,h⟩ := firstLow (x:=x) (a:=a) ⟨j,v⟩
  have q : i≤j := Nat.le_of_not_gt (fun f => h.2 _ f v)
  exact ⟨i,by omega,h⟩

end Rule30.Coupler.Wicket.Dual
