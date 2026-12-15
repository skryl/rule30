import Rule30.WatchHeadCanalBeatDelay

/-! The western prescription is readable even if a request
changes the course of the original orbit before closure. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
open Watched.Control (Rail pairs shove push)
open Bell.Crest.Scan.Split.Grid.Series (Bank synchronized increasing separated)
open Compare.Series (second sites ready model)
open Compare (Clear)
open Bell.Crest.Scan.Split.Grid.Series (stageMember injective)
open Compare.Series (lastSlot)
variable {a b : Bank} {n k d : Nat} {x : Row}

theorem high (e : Origin x 0) : x 0=true := by
  have r := e 0
  rw [Int.natCast_zero,Int.neg_zero] at r
  exact r

theorem exposed (h : Origin x n) (q : Gap.Blank x n) : run x n 0=true :=
  high (closedAt h (travels (d:=n) h q (by omega) (by omega)).1)

theorem distinguishing (h : Origin x n) (q : Gap.Blank x n) (g : Origin x k) : k≤n := by
  by_cases l : k≤n
  · exact l
  have e := (vacant g q (by omega)).2
  rw [exposed h q] at e
  contradiction

theorem recover (h : Origin x n) (g : Origin x k) : n=k := by
  let y := board n []
  have p : Origin y n := loaded _ _
  have r : Origin y k := fun i => (p i).trans ((h i).symm.trans (g i))
  have z (j : Nat) : Gap.Blank y j := blank.mpr (by simp)
  exact Nat.le_antisymm (distinguishing r (z _) p) (distinguishing p (z _) r)


theorem distinct (e : cutoff n=cutoff k) : n=k := by
  unfold cutoff at e;split at e <;> split at e <;> omega

theorem decode (e : layout a=layout b) (h : a.h=b.h) : a=b := by
  have p : Origin (layout a) (deadline a) := loaded _ _
  rw [e] at p
  have u : deadline a=deadline b := recover p (loaded _ _)
  have n : a.n=b.n := by
    unfold deadline Compare.Series.first at u
    rw [h] at u
    exact injective _ (distinct u)
  have m : a.mask=b.mask := by
    apply List.ext_getElem (by rw [a.shape,b.shape,h])
    intro i l r
    have q := visible a i
    have f := a.shape
    have t : i≠lastSlot a.h := by rw [←show a.mask.length=lastSlot a.h from f];omega
    rw [h] at t
    rw [e,h,visible b i,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] at q
    cases b1 : a.mask[i] <;> cases b2 : b.mask[i] <;> simp [t,b1,b2] at q ⊢
  cases a;cases b;simp_all

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Beat
