import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeNorCompanion

/-!
A fixed mode determines the true single-tick or two-tick feedback law.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Powered (x : Row) (o d : Int) (T p : Nat) (m : Bool) :=
  let a := lane x o (d+2)
  (∀t≥start T p, a t=(!rail x o (t-1) d)) ∧
  if m then
    ∀t≥start T p, ∃s,t+4≤s ∧ s≤t+p+7 ∧
      Twin a (lane x o (d+5)) (lane x o (d+6)) (lane x o (d+7))
        (lane x o (d+8)) s
  else Reset a (lane x o (d+3)) (start T p)

variable {x : Row} {o d : Int} {T p : Nat}

theorem powered (h : Toggle x o d T (4*p)) (v : 0<4*p) :
    Powered x o d T (4*p) (mode x o d T (4*p)) := by
  refine ⟨?_,?_⟩
  · intro t k
    unfold start prime at k
    have b := Write.Face.copied h (t:=t-1) (by omega)
    rw [show t-1+1=t by omega] at b
    exact b
  have g : Reset (lane x o (d+2)) (lane x o (d+3)) (start T (4*p)) :=
    fun _ k => reset h _ (by unfold start at k;omega)
  cases e : mode x o d T (4*p) with
  | false => exact g
  | true =>
    have w : Dry (lane x o (d+2)) (lane x o (d+3)) (start T (4*p)) := by
      apply Classical.byContradiction
      intro l
      have y := (test (mirror h) (reset h) v).mpr l
      unfold mode start at e
      rw [y] at e
      contradiction
    have a : Anti (lane x o (d+2)) (start T (4*p)) (2*(2*p)) := by
      rw [show 2*(2*p)=4*p by omega]
      exact fun _ k => mirror h _ (by unfold start at k;omega)
    simp only [↓reduceIte]
    intro t u
    have b := block x o d (start T (4*p))
    obtain ⟨s,k,l,r⟩ := prepare a g w b.1 u
    have z := lanes x o (d+6) (start T (4*p))
    rw [show d+6+1=d+7 by omega,show d+6+2=d+8 by omega] at z
    exact ⟨s+4,by omega,by omega,twins b z (by omega) r⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Nor
