import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetCommon

/-!
Attach the final physical write to the recurring register with the original absolute tails.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def anchor (y x : Row) (z o d : Int) (t U : Nat) (w : Nat → Bool) (k : Nat) :=
  restart (stages y z d t w (4*k)) x (place z (4*k)) o d (whenAt t (4*k)) U

variable {x y y' : Row} {o z d : Int} {t T U n N : Nat} {b c : Bool}

theorem anchorWest (h : block y z d t=home b) (g : block y' z d t=home c)
    (a : Boundary y y' (intercept z d t) t) (p : ∀i<intercept z d t,y i=y' i)
    (x : Row) (o : Int) (U : Nat) (w : Nat → Bool) (k : Nat) :
    ∀i<intercept z d t,anchor y x z o d t U w k i=anchor y' x z o d t U w k i :=
  joinWest (boundaries h g a w (4*k)) (stageWest h g a p w (4*k)) _

theorem westAligned (k : Nat) (h : Drifted y (place (origin N) (4*k)+3) t) :
    ∀q≥48*t,y (-908-↑q)=band 0 (q+23) := by
  intro q l
  have b := retreat (j:=0) (x:=y) (o:=place (origin N) (4*k)+3)
    (t:=t) (fun i _ => congrFun h.1 i) (q+2*release N+28*k+3) (by omega)
  rw [show place (origin N) (4*k)+3-↑(q+2*release N+28*k+3 : Nat)= -908-↑q
    by unfold place origin;omega] at b
  rw [b]
  apply rotation
  unfold release Bank.start Wave.base Recovery.bias
  omega

theorem anchoring (h : Drifted x o T) (q : Landing x o T n U)
    (a : block y (origin N) (address x o T n) t=home b)
    (p : U%4=t%4) (r : Fixed y t) (w : Nat → Bool) (k : Nat) :
    let d := (↑(address x o T n) : Int)
    let Y := anchor y x (origin N) o d t U w k
    let s := whenAt t (4*k)
    let z := place (origin N) (4*k)+3
    Keeps Y y (intercept (origin N) d t) ∧ Fixed Y s ∧ Executed Y (origin N) d t b w (4*k) ∧
      Stored Y x z o s U T n (fold b w (4*k)) ∧ Echo Y z d s (period n) (fold b w (4*k)) := by
  intro d Y s z
  have v := runs a w (4*k)
  have e : Keeps Y (stages y (origin N) d t w (4*k))
      (intercept (place (origin N) (4*k)) d (whenAt t (4*k))) :=
    untouched _ _ _ _
  have f := v.1.comp e (by rw [pitch];unfold d;omega)
  have u := returned h q (show U%4=s%4 by unfold s whenAt;omega) v.2.2
  refine ⟨f,⟨westAligned k u.1.1,?_⟩,v.2.remains e,u,replayed h q u⟩
  obtain ⟨j,l⟩ := r.2
  refine ⟨j+(intercept (origin N) d t).toNat,?_⟩
  intro i g
  exact (f i (by unfold d at g;omega)).trans (l i (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
