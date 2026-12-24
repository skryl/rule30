import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowDivision

/-! View a later physical row in translated coordinates. Waiting for a whole number of available pulses changes the bias and preserves the complete remaining program. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {n B i j : Nat} {f : Tape → Tape}

def view (y : Row) (t w : Nat) : Row := fun x => Rule30.run y t (x+↑t-↑w)

theorem later (x : Tape) (n t w : Nat) :
    view (Double.config x n) t w=Double.config (steps x t) (n+w) := by
  funext a
  rw [view,Double.translate,Double.config,RingScan.row]
  split
  · have v := Cascade.ahead (RingScan.row x) 0 (RingScan.blank x) t
      (↑(n+w+407:Nat)-a) (by omega)
    rw [Cascade.frame] at v
    rw [←v]
    congr 1 <;> omega
  rw [←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

theorem spending (p : Supports f n B i j) {k a : Nat} (g : k+a=i) :
    Supports f n (B+k) a j := by
  intro s
  rw [Nat.add_assoc,g]
  exact p s

theorem delay (p : Supports f n B i j) {k a : Nat} (g : k+a=i) (u : Program) :
    steps (ready f n B j u) (15*k)=ready f n (B+k) j u := by
  have h : ∀q<n,ready f n B j u q=head f B (u 0) q := fun _ v => if_pos v
  have v : ∀q<n,steps (ready f n B j u) (15*k) q=head f (B+k) (u 0) q := by
    intro q l
    rw [through h _ _ l,head,head,←steps_add,show 28+15*B+15*k=28+15*(B+k) by omega]
  have w : drop (ready f n B j u) n=film u j := Rec.tail _ _ _
  have b : At (steps (ready f n B j u) (15*k)) n (train pulse [] k) := by
    rw [At,reads v]
    exact pulses (spending p g) _ (by omega)
  have z := held (locks u j) w b
  funext q
  conv => rhs;rw [ready,page,Rec.concat]
  split
  · exact v q (by omega)
  rename_i l
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [Nat.add_sub_cancel_left]
  exact congrFun z e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
