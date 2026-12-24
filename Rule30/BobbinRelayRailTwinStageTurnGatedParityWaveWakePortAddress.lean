import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortSplice

/-!
The loaded locations are the actual first generated taps of the new orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x y : Row} {o z : Int} {T s t n i : Nat}

theorem before (h : Drifted x o T) (v : i≤n) :
    address x o T i≤address x o T n := by
  rcases Nat.eq_or_lt_of_le v with rfl|u
  · exact Nat.le_refl _
  exact Nat.le_of_lt (strict h u)

theorem addresses (h : Drifted x o T) (a : Drifted y z t)
    (l : since x o T (n+1)≤s) (g : Joined y x z o t s T n) (v : i≤n) :
    address y z t i=address x o T i := by
  obtain ⟨e,_,b⟩ := g.2
  have q := ready l i (by omega)
  have m := before h v
  have J (u : Nat) (j : Nat) (w : j≤address x o T i) :
      rail y z (t+u) j=rail x o (s+e+u) j := b u j (by omega)
  have f := taps h i
  symm
  apply Write.Face.early a (Nat.le_refl _) i f.1
  · intro k u
    have c := J 0 k (by omega)
    rw [Nat.add_zero,Nat.add_zero] at c
    rw [J _ _ (by omega),c]
    exact f.2.2.1 _ u _ (by unfold readyAt at q;omega)
  rw [Nat.add_assoc,J _ _ (Nat.le_refl _),J (period i) _ (Nat.le_refl _),←Nat.add_assoc]
  rw [(f.2.2.2 (s+e+period i) (by unfold readyAt at q;omega)).1]
  cases rail _ _ _ _ <;> decide

theorem replay (h : Drifted x o T) (a : Drifted y z t)
    (l : since x o T (n+1)≤s) (g : Joined y x z o t s T n) :
    ∃e,(e=0 ∨ e=period n) ∧
      ∀u,∀i≤n,read y z t (t+u) i=read x o T (s+e+u) i := by
  obtain ⟨e,w,b⟩ := g.2
  refine ⟨e,w,?_⟩
  intro u i v
  rw [read,read,addresses h a l g v]
  exact b u _ (by have := before h v;omega)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
