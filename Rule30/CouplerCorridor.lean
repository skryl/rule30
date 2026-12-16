import Rule30.CompassQueueFlareResendRiseRoute
import Rule30.CompassQueueFlareClock

/-! A clean stretch before an arbitrary eastern suffix. Both twenty-nine
and forty tick extensions are available at every landing, without a
choice of path or future launch. Clear is a space-time condition. In the special
case of Clear.initial only the ordinary light cone is needed. -/
namespace Rule30.Coupler.Corridor
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend
open Queue.Flare.Resend.Rise
open Center.Reverse (word)
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x : Row} {D k t : Nat}

def phaseAt (k t : Nat) := (13*k+39*t)%143=0

def Clear (x : Row) (D : Nat) := ∀ k t : Nat, k≤D → 29*k≤t → t≤40*k →
  phaseAt k t → ∀ j≤75,∀ i<(19:Int),run (run x t) j (site k+i)=bit (47+i+39*↑j)

theorem phaseAt.step {s : Nat} (p : phaseAt k t) (w : s=29 ∨ s=40) :
    phaseAt (k+1) (t+s) := by
  unfold phaseAt at *
  omega

theorem aligned (p : Chain x 0 k t) : phaseAt k t := by
  induction p with
  | start => unfold phaseAt;decide
  | step _ _ w _ ih => exact ih.step w

private theorem window {y : Row} (a r : Int) (m : Nat)
    (v : ∀ i:Nat, i<m → y (a+↑i)=bit (r+↑i)) :
    word y a m=word bit r m := by
  induction m generalizing a r with
  | zero => rfl
  | succ m ih =>
    have g := v 0 (by omega)
    simp only [Int.natCast_zero,Int.add_zero] at g
    rw [word,word,g,ih]
    intro i l
    rw [show a+1+↑i=a+↑(i+1:Nat) by omega,show r+1+↑i=r+↑(i+1:Nat) by omega]
    exact v _ (by omega)

theorem Clear.initial (h : ∀ i<(103:Int)+53*↑D,x i=bit (38+i)) : Clear x D := by
  intro k t l _ u p j v i w
  let a := (103:Int)+53*↑D
  have z : Base x a (38+a) := fun r e => by
    rw [h r e,show 38+a+(r-a)=38+r by omega]
  rw [←run_add,z.below _ _ (by unfold site a;omega)]
  apply Flare.same
  unfold a site
  unfold phaseAt at p
  omega

theorem Clear.rest (h : Clear x D) (l : k≤D) (a : 29*k≤t) (u : t≤40*k)
    (p : phaseAt k t) : Port.Rest (run x t) (site k) := by
  have v (i : Int) (r : i<19) : run x t (site k+i)=bit (47+i) := by
    simpa [run] using h _ _ l a u p 0 (by decide) i r
  constructor
  · intro i r
    have z := v (i-site k) (by omega)
    rwa [show site k+(i-site k)=i by omega] at z
  rw [window (site k) 47 9 (fun i b => v _ (by omega))]
  decide +kernel

theorem Clear.neutral (h : Clear x D) (l : k≤D) (a : 29*k≤t) (u : t≤40*k)
    (p : phaseAt k t) : Neutral (run x t) k := by
  intro j b
  have v (i : Int) (r : i<19) :
      run (run x t) (11*j+9) (site k+i)=bit (398+i) := by
    rw [h _ _ l a u p _ (by omega) _ r]
    exact Flare.same (by omega)
  constructor
  · rw [opened,v _ (by decide)]
    decide +kernel
  intro q
  have w := q.2
  have g (i : Nat) (e : i<9) :
      run (run x t) (11*j+9) (gate (k+1)+↑i)=bit (408+↑i) := by
    rw [show gate (k+1)+↑i=site k+(10+↑i) by unfold gate site;omega,
      v _ (by omega),show (398:Int)+(10+↑i)=408+↑i by omega]
  rw [window _ _ _ g] at w
  exact (by decide +kernel : (shield (10%11)).testBit (word bit 408 9)≠true) w

end Rule30.Coupler.Corridor
