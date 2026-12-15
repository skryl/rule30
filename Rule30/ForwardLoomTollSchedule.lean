import Rule30.ForwardLoomTollCode

/-! Distinct masks give distinct contact dates on the same ray.
At contact, even the entire moving upper half is the same for
all masks with a common flag. -/
namespace Rule30.ForwardLoom.Toll
open HiddenTile
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (comparison)
open Focus.Path (seed)
open Ruler (frame)

variable {d : Nat} {u v x y : Bits} (h : Sieve.Fits d u v) (g : Sieve.Fits d x y)
include h g in
theorem unique : Sieve.time d u v=Sieve.time d x y ↔ u=x ∧ v=y := by
  constructor
  · intro e
    have l := Sieve.arrival h
    have r := Sieve.arrival g
    have z := Nat.eq_of_mul_eq_mul_left (seed Sieve.program).positive e
    have a : launch 0 (Sieve.raw d u v true)=launch 0 (Sieve.raw d x y true) := by omega
    have b := (comparison 0 (Sieve.raw d u v true) (Sieve.raw d x y true)).mp (by rw [a])
    have k := Sieve.masks h true
    rw [b,(Sieve.masks g true).1,(Sieve.masks g true).2] at k
    exact ⟨k.1.symm,k.2.symm⟩
  rintro ⟨rfl,rfl⟩
  rfl

def epoch (d : Nat) (b : Bool) := if b then Sieve.rank d else Sieve.rank d+Sieve.gap d

variable (b : Bool)

include h in
theorem reaches : launch 0 (Sieve.raw d u v b)+Sieve.age d u v=epoch d b := by
  cases b
  · rw [Sieve.difference h,Nat.add_right_comm,Sieve.arrival h]
    rfl
  exact Sieve.arrival h

theorem eastern (i : Int) (l : 0≤i) :
    frame (physical h b) (Sieve.time d u v) (ray d+i)=
    (Sieve.basis d).row (epoch d b) ((Sieve.basis d).tap (Sieve.address d+1)+i) := by
  have z := (plan h b).trace (Sieve.time d u v) (ray d+i) (by rw [atRay];omega)
  rw [atStart,show ray d+i+((Sieve.basis d).tap (Sieve.address d+1)-ray d)=
    (Sieve.basis d).tap (Sieve.address d+1)+i by omega] at z
  rw [←reaches h b,←Focus.aged]
  exact z

theorem same (i : Int) (l : 0≤i) :
    run (physical h b) (Sieve.time d u v) (ray d+↑(Sieve.time d u v)+i)=
    run (physical g b) (Sieve.time d x y) (ray d+↑(Sieve.time d x y)+i) := by
  rw [Int.add_right_comm (ray d) _ i,Int.add_right_comm (ray d) (↑(Sieve.time d x y)) i]
  exact (eastern h b i l).trans (eastern g b i l).symm

theorem lower (i : Int) (l : i<spot d) :
    run (physical h false) (clock d) i=run (physical h true) (clock d) i := by
  have f (a : Bool) :
      run (physical h a) (clock d) i=
        Sieve.Gate.panel (fun _ => false) (Mirror.masks u v) (Elm.site (date d)+i) := by
    rw [←atJoin h a,physical,Port.physical,Fir.view_run,Fir.view,Port.site,atDate]
    have k := (plan h a).admitted.1
    have r : Elm.site (date d)+i<Sieve.Gate.pin (plan h a).vs.length := by
      rw [←atSpot h a,Port.site,atDate] at l
      omega
    rw [k _ r,Sieve.Gate.lower _ (fun _ => false) _ r]
    rfl
  rw [f false,f true]

end Rule30.ForwardLoom.Toll
