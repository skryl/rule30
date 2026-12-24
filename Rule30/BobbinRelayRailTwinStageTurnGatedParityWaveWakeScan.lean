import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeLimit

/-!
No waiting for the size bound is necessary. At each lane compare the cell with its value p ticks later, then proceed to the next lane.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def probe (x : Row) (o : Int) (T p i : Nat) := changed x o p (due T p i) i

variable {x : Row} {o : Int} {T p : Nat}

theorem scan (h : Drifted x o T) (l : 0<p) (m : p%4=0) (n : Nat)
    (z : ∀i : Nat,0<i → i≤n → probe x o T p i=false) :
    Prefix x o (due T p n) p n := by
  induction n with
  | zero => exact checked h l m 0 (Nat.le_refl _) (fun i u v => by omega)
  | succ n ih =>
    have b := ih (fun i u v => z i u (by omega))
    intro d f g
    rw [progress]
    by_cases a : d≤↑n
    · exact delay (b d f a) (by omega)
    have u := two (d:=d) (b _ (by omega) (by omega)) (b _ (by omega) (by omega)) l
    rcases u with w|w
    · exact w
    have s := z (n+1) (by omega) (Nat.le_refl _)
    rw [probe,progress,show ↑(n+1 : Nat)=d by omega,disjoint w (Nat.le_refl _)] at s
    contradiction

theorem witness (h : Drifted x o T) (l : 0<p) (m : p%4=0) :
    ∃i : Nat,0<i ∧ i≤budget p ∧ probe x o T p i=true := by
  apply Classical.byContradiction
  intro g
  apply impossible h (show T≤due T p (budget p) by unfold due;omega) l
  apply scan h l m
  intro i u v
  cases z : probe x o T p i with
  | false => rfl
  | true => exact False.elim (g ⟨i,u,v,z⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
