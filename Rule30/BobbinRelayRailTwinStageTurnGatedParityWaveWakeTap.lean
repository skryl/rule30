import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakeFind

/-!
Exactly the first nonmatching lane flips after p ticks and returns after 2p. The lane immediately west of it is permanently low.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Tap (x : Row) (o : Int) (T p d : Nat) :=
  0<d ∧ d≤budget p ∧
  (∀i : Nat,i<d → Regular x o i (due T p d) p) ∧
  Toggle x o d (due T p d) p

variable {x : Row} {o : Int} {T p d t : Nat}

theorem active (h : Drifted x o T) (l : 0<p) (m : p%4=0) :
    Tap x o T p (mark x o T p) := by
  obtain ⟨a,b,y,z⟩ := selected h l m
  generalize mark x o T p=d at *
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm 1 n] at *
  have q := scan h l m n (fun i _ g => z i (by omega))
  refine ⟨by omega,b,?_,?_⟩
  · intro i g
    exact delay (q i (by omega) (by omega)) (earlier (Nat.le_succ _))
  have v := two (d:=↑(n+1 : Nat)) (q _ (by omega) (by omega))
      (q _ (by omega) (by omega)) l
  rw [progress]
  rcases v with e|e
  · rw [probe,progress,changed,e _ (Nat.le_refl _)] at y
    simp at y
  exact e

theorem settled (a : Tap x o T p d) (l : due T p d≤t) :
    (∀i : Nat,i<d → rail x o (t+p) i=rail x o t i) ∧
    rail x o (t+p) d=(!rail x o t d) ∧
    rail x o t (↑d-1)=false ∧ rail x o (t+2*p) d=rail x o t d :=
  ⟨fun _ u => a.2.2.1 _ u t l,(a.2.2.2 t l).1,(a.2.2.2 t l).2,restored a.2.2.2 t l⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake
