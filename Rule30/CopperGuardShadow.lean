
import Rule30.CopperGuardPromptQuiet

/-!
In the master coordinates the genuine head cell is always far
east of the stationary interface. Use periodicity of the protected
exterior to shift the known dyadic disagreement within one period
of the boundary. This sharpens the coarse calibration bound.
-/
namespace Rule30.Copper.GuardShadow
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (site ray basis)

variable (p : Program)

theorem periodShift (t : Nat) {i j : Int} (a : i+↑t<6) (b : j+↑t<6)
    (d : i%143=j%143) : frame (stock p) t i=frame (stock p) t j := by
  obtain ⟨s,g⟩ := clean p
  rw [frame,frame,(s.protected g _).1 _ a,(s.protected g _).1 _ b]
  exact same (by omega)

theorem drift_bound (j : Nat) :
    -(↑(scale p*2^j):Int)-143≤(master p).tap j := by
  let t := scale p*2^j
  let a := inspect (-108) t
  have d : t=2^(degree p+30+j) := by
    rw [Nat.pow_add,Nat.pow_add]
    rfl
  have g : frame (stock p) t a≠stock p a := by
    unfold a
    rw [d]
    exact (base p).changed _
  have l : a+2*↑t< -108 := Queue.Flare.deep _ _
  let i := -↑t-143+(a+↑t)%143
  have v : a%143=i%143 := by unfold i;omega
  have e : i+↑t<6 := by unfold i;omega
  have k : stock p a=stock p i := by
    have z := periodShift p 0 (i:=a) (j:=i) (by omega) (by omega) v
    rwa [Ruler.origin] at z
  have r : i≤(master p).tap j := by
    apply Int.le_of_not_gt
    intro u
    apply g
    rw [periodShift p t (by omega) e v,k]
    exact ((master p).change j).2 i u
  exact Int.le_trans (show -↑t-143≤i by unfold i;omega) r

theorem ray_bound (j : Nat) :
    -(2: Int)*↑(scale p*2^j)-143≤ray p j := by
  have e := drift_bound p (j+1)
  rw [Nat.pow_succ,←Nat.mul_assoc] at e
  unfold GuardPrompt.ray
  omega

theorem power (j : Nat) : width≤scale p*2^j :=
  Nat.le_trans (large p) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem launch (w : Word) (r j : Nat) (h : live p w j) :
    2*↑(scale p*2^j)+14 < site p r j (tick p w j) + ↑(distance p (age 0 w)) - ↑(distance p r) := by
  have e : (current p w).E=age 0 w := rfl
  have a := (Queue.Binary.reaches e h).2.1
  rw [e] at a
  have b := congrArg (Nat.mul (scale p)) a
  change scale p*(age 0 w+elapsed p w j)=scale p*age j _ at b
  rw [show age j (state p w j).tape=2^j*(2*body (state p w j).tape+5) from rfl,
    Nat.mul_add,←Nat.mul_assoc] at b
  have c := Nat.mul_le_mul_left (scale p*2^j)
    (Nat.le_add_left 5 (2*body (state p w j).tape))
  rw [←b] at c
  have z := ray_bound p j
  have u := power p j
  unfold width at u
  rw [site,tick,distance,distance,distance]
  omega

end Rule30.Copper.GuardShadow
