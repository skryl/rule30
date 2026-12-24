import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePump

/-!
If all pairs up to this finite bound were p-periodic, two sites a whole number of background periods apart would have identical tails, contradicting the output.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def budget (p : Nat) := 28*4^p+1

variable {x : Row} {o : Int} {T p t : Nat}

theorem forbid (h : Drifted x o T) (l : T≤t) {i j : Nat} (a : i<j)
    (r : Match x o t (28*↑i) (28*↑j)) : False := by
  have k := slide r (28*j) t (Nat.le_refl _)
  let n := 28*j-28*i-1
  have z : n%28=27 := by unfold n;omega
  have w := congrArg Prod.snd k
  dsimp only [lane] at w
  rw [show 28*(i : Int)-↑(28*j : Nat)+1= -↑n by unfold n;omega,
      show 28*↑j-↑(28*j : Nat)+1=(1 : Int) by omega,
      (sustained h l).2,rotation t n 27 (by omega)] at w
  exact (sustained h l).1 w.symm

theorem impossible (h : Drifted x o T) (k : T≤t) (l : 0<p) :
    ¬Prefix x o t p (budget p) := by
  intro g
  have r (i : Nat) (e : i≤4^p) : Recurs x o t p (28*↑i) := by
    unfold budget at g
    exact ⟨g _ (by omega) (by omega),g _ (by omega) (by omega)⟩
  obtain ⟨i,j,a,b,v⟩ := duplicate x o t p
  exact forbid h k a (matched (r i (by omega)) (r j b) l v)

theorem found (h : Drifted x o T) (l : 0<p) (m : p%4=0)
    (e : due T p (budget p)≤t) :
    ∃i : Nat,0<i ∧ i≤budget p ∧ changed x o p t i=true := by
  apply Classical.byContradiction
  intro y
  apply impossible h (show T≤due T p (budget p) by unfold due;omega) l
  apply checked h l m _ e
  intro i u v
  cases z : changed x o p t i with
  | false => rfl
  | true => exact False.elim (y ⟨i,u,v,z⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
