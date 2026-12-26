import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetSlot

/-!
Five additional prepared material cells supply the edge for the physical transfer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def diagonal (x : Row) (o d : Int) (t : Nat) :=
  let H := intercept o d t
  splice x H t (fun i => decide (i=↑t+H-5 ∨ i=↑t+H-4 ∨ i=↑t+H-2))

variable {x y : Row} {o d : Int} {t : Nat} {b w : Bool}

theorem slant (x : Row) (o d : Int) (t : Nat) :
    Keeps (diagonal x o d t) x (intercept o d t) ∧ Edge (diagonal x o d t) o d t := by
  refine ⟨untouched _ _ _ _,?_⟩
  unfold Edge Saw diagonal rail
  simp only
  repeat rw [terminal _ _ _ _ _ (by unfold intercept;omega)]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not]
  unfold intercept
  omega

private theorem onPair {u : Nat} {e : Int} {v : Bool} (h : Saw x o e u v)
    (g : Saw y o e u v) (H : Int) (l : ↑u+H=o-↑u+e) :
    Rule30.run x u (↑u+H)=Rule30.run y u (↑u+H) ∧
      Rule30.run x u (↑u+H+1)=Rule30.run y u (↑u+H+1) := by
  rw [l,show o-↑u+e+1=o-↑u+(e+1) by omega]
  exact ⟨h.1.trans g.1.symm,h.2.trans g.2.symm⟩

theorem angled (h : Boundary x y (intercept o d t) t)
    (a : Path (diagonal x o d t) o d t) (g : Path (diagonal y o d t) o d t) :
    Boundary (diagonal x o d t) (diagonal y o d t) (intercept (o+7) d (t+6)) (t+6) := by
  intro i l
  by_cases e : i<t+1
  · exact cover h _ (by unfold intercept;omega) i e
  rcases a with ⟨p,q,r,s,z⟩
  rcases g with ⟨p',q',r',s',z'⟩
  rcases (show i=t+1 ∨ i=t+2 ∨ i=t+3 ∨ i=t+4 ∨ i=t+5 by omega) with u|u|u|u|u <;> subst i
  · exact onPair p p' _ (by unfold intercept;omega)
  · exact onPair q q' _ (by unfold intercept;omega)
  · exact onPair r r' _ (by unfold intercept;omega)
  · exact onPair s s' _ (by unfold intercept;omega)
  exact onPair z z' _ (by unfold intercept;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target
