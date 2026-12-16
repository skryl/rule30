import Rule30.CouplerFreshSpeedRun

/-! Return a live pair unchanged on the 39-tick, 18-cell clock.
Twenty adjacent lengths and a 20-block stride cover all n ≥ 36. -/
namespace Rule30.Coupler.Fresh.Speed
open Center.Reverse (word)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
open Echo (Has West Segment Runs route)
open Duo (live)
open Triple (passes)
set_option maxRecDepth 12000
set_option maxHeartbeats 2300000
set_option Elab.async false

variable {x y z p q : Row} {i j : Int} {m n k r s t u : Nat} {a b c d e f v : Bool}
variable {h : Hop} {cs ds : List Hop}

def base : List Hop := [.arc,.ring,.ring,.arc,.ring,.ring]

def short : Nat → List Hop
  | 36 => [.coil,.coil,.tick,.coil,.fan,.tick,.tick,.ring,.tick,.coil,.fan,.arc,.tick,.coil]
  | 37 => [.arc,.tick,.coil,.arc,.coil,.arc,.coil,.arc,.fan,.fan,.arc,.arc]
  | 38 => [.coil,.tick,.tick,.swap,.fan,.fan,.tick,.ring,.tick,.tick,.fan,.coil,.ring,.tick,.ring]
  | 39 => [.ring,.fan,.coil,.fan,.fan,.arc,.fan,.arc,.arc,.coil,.arc]
  | 40 => [.arc,.ring,.ring,.arc,.ring,.ring,.arc,.ring,.ring,.arc,.ring,.ring]
  | 41 => [.swap,.fan,.tick,.tick,.arc,.arc,.tick,.arc,.tick,.coil,.tick,.fan,.arc,.swap,.tick,.arc,.tick,.arc]
  | 42 => [.arc,.ring,.ring,.arc,.ring,.ring,.arc,.arc,.coil,.ring,.tick,.coil,.coil,.tick,.tick]
  | 43 => [.tick,.fan,.fan,.fan,.swap,.arc,.tick,.arc,.coil,.arc,.fan,.fan,.tick,.coil,.tick]
  | 44 => [.arc,.ring,.ring,.arc,.ring,.ring,.fan,.fan,.coil,.tick,.ring,.tick,.ring,.coil]
  | 45 => [.fan,.fan,.coil,.tick,.arc,.ring,.fan,.fan,.tick,.fan,.fan,.fan,.tick,.swap]
  | 46 => [.arc,.ring,.ring,.arc,.ring,.ring,.arc,.fan,.coil,.coil,.tick,.coil,.tick,.tick,.tick,.tick,.tick,.tick,.swap]
  | 47 => [.coil,.ring,.coil,.flip,.ring,.ring,.coil,.coil,.tick,.ring,.ring,.ring,.coil,.flip]
  | 48 => [.arc,.ring,.ring,.arc,.ring,.ring,.fan,.swap,.ring,.swap,.ring,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.tick,.fan]
  | 49 => [.arc,.fan,.arc,.fan,.arc,.tick,.swap,.fan,.tick,.arc,.arc,.ring,.ring,.arc,.ring,.ring]
  | 50 => [.arc,.ring,.ring,.arc,.ring,.ring,.ring,.arc,.ring,.ring,.ring,.arc,.arc,.ring,.ring]
  | 51 => [.arc,.fan,.arc,.fan,.arc,.tick,.swap,.fan,.tick,.arc,.arc,.arc,.coil,.ring,.tick,.coil,.coil,.tick,.tick]
  | 52 => [.arc,.ring,.ring,.arc,.ring,.ring,.arc,.arc,.coil,.coil,.fan,.coil,.coil,.ring,.tick,.flip]
  | 53 => [.arc,.fan,.arc,.fan,.arc,.tick,.swap,.fan,.tick,.arc,.fan,.fan,.coil,.tick,.ring,.tick,.ring,.coil]
  | 54 => [.arc,.ring,.ring,.arc,.ring,.ring,.coil,.flip,.fan,.coil,.fan,.ring,.coil,.fan,.ring]
  | 55 => [.arc,.fan,.arc,.fan,.arc,.tick,.swap,.fan,.tick,.arc,.arc,.fan,.coil,.coil,.tick,.coil,.tick,.tick,.tick,.tick,.tick,.tick,.swap]
  | _ => []

theorem fast : Returns 20 base := by
  unfold Returns
  decide +kernel

set_option maxHeartbeats 11000000 in
theorem small (i : Fin 20) : Returns (36+i.val) (short (36+i.val)) := by
  unfold Returns
  decide +revert +kernel

def program (n : Nat) : List Hop :=
  if n<56 then short n else base++program (n-20)
termination_by n
decreasing_by omega

theorem exactDelay (g : 36≤n) : Returns n (program n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [program]
    split
    · rename_i h
      have q := small ⟨n-36,by omega⟩
      dsimp only at q
      rwa [show 36+(n-36)=n by omega] at q
    have f := fast.add (ih (n-20) (by omega) (by omega))
    rwa [show 20+(n-20)=n by omega] at f

theorem delay (g : 36≤n) (w : West z (tape (program n) p)) (l : Has z (live a b)) :
    West (aim z (39*n) (18*n)) p ∧ Has (aim z (39*n) (18*n)) (live a b) :=
  (exactDelay g).execute w l

theorem affine {k m : Nat} (g : 36≤2*k+m)
    (w : West (aim z (39*k) (18*k)) (tape (program (2*k+m)) p))
    (l : Has (aim z (39*k) (18*k)) (live a b)) :
    let y := aim z (39*(3*k+m)) (18*(3*k+m))
    West y p ∧ Has y (live a b) := by
  have r := delay g w l
  rw [←later,show 39*k+39*(2*k+m)=39*(3*k+m) by omega,
    show 18*k+18*(2*k+m)=18*(3*k+m) by omega] at r
  exact r

end Rule30.Coupler.Fresh.Speed
