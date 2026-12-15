import Rule30.WatchHeadCanalCounterpointStart

/-! One receiver works for both routes, including the diagnostic
histories. There is no alarm test at a moving site in the verdict. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
open Watched.Control.Seven.Edge Sound

namespace Reach

variable {n k : Nat} {y : Nat → Row} {v : Result}
variable (g : Reach (site n) 0 k v y)
include g

theorem lowerAt (i : Nat) (h : i≤k) : Lower (y i) 0 (i+n) := by
  have z : Lower (y i) (site n) (0+i) := by
    rcases Nat.lt_or_eq_of_le h with l|rfl
    · exact (g.earlier i l).1
    exact g.limit
  simpa only [site,Int.sub_self,Nat.zero_add] using Fork.westward z n

theorem absent (q : v.send=false) : Prime.Wire.regular n y := by
  intro i
  apply Sound.normal
  by_cases a : i<k
  · exact g.lowerAt _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  clear a
  rw [g.future]
  induction j with
  | zero => exact g.lowerAt k (by omega)
  | succ j ih =>
    have d := (g.rejected q).forever (n+v.station) j
    rw [show site n+41*↑v.station-41*↑(n+v.station:Nat)=0 by unfold site;omega] at d
    rw [show k+(j+1)+n=k+j+n+1 by omega]
    exact ih.next d

theorem arrived (q : v.send=true) :
    First (y k) 0 (129*(n+v.station)) ∧ Pulse (y (k+129*(n+v.station))) 0 := by
  have e := (g.accepted q).arrival (n+v.station)
  rw [show site n+41*↑v.station-41*↑(n+v.station:Nat)=0 by unfold site;omega] at e
  rw [g.future]
  exact e

theorem intact (q : v.send=true) (i : Nat) (l : i≤k+129*(n+v.station)) :
    Lower (y i) 0 (i+n) := by
  by_cases a : i<k
  · exact g.lowerAt _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
  clear a
  rw [g.future]
  induction j with
  | zero => exact g.lowerAt k (by omega)
  | succ j ih =>
    rw [show k+(j+1)+n=k+j+n+1 by omega]
    exact (ih (by omega)).next ((g.arrived q).1.2 j (by omega))

theorem first (q : v.send=true) (p : k%13=(11+v.station)%13) (l : 13≤k) :
    Prime.Wire.Broken n y (k+129*(n+v.station)+1) := by
  refine ⟨by omega,fun i h => Sound.normal (g.intact q _ (by omega)),?_,?_⟩
  · have e : (k+129*(n+v.station)+1+n)%13=12 := by omega
    simp only [beat,ground,Canal.field,e]
    rfl
  have h := g.intact q (k+129*(n+v.station)) (by omega)
  rw [g.future] at h
  rw [Nat.add_assoc,g.future,run]
  exact disturbed h ((atZero _).mpr (g.arrived q).1.1) (by omega)

end Reach

variable (n : Nat) (a b : Bool)

def tick (n : Nat) (a : Bool) := (if a then 14585 else 13363)+129*n

theorem complete :
    Reach (site n) 0 (cost (outcome a b) (routine a b)) (outcome a b)
      (run (board n a b)) := by
  obtain ⟨h,e⟩ := checked (original a b) (site n)
  rw [e rfl] at h
  exact h

theorem firesAt (h : a≠b) : Prime.Wire.Broken n (run (board n a b)) (tick n a) := by
  cases a <;> cases b <;> first | exact False.elim (h rfl) | skip
  · have v := (complete n false true).first rfl (by decide) (by decide)
    change Prime.Wire.Broken _ _ (1752+129*(n+90)+1) at v
    rw [show 1752+129*(n+90)+1=tick n false by simp only [tick,Bool.false_eq_true,if_false];omega] at v
    exact v
  have v := (complete n true false).first rfl (by decide) (by decide)
  change Prime.Wire.Broken _ _ (652+129*(n+108)+1) at v
  rw [show 652+129*(n+108)+1=tick n true by simp only [tick,if_true];omega] at v
  exact v

theorem forever (h : a=b) : Prime.Wire.regular n (run (board n a b)) := by
  subst b
  exact (complete n a a).absent (by cases a <;> rfl)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
