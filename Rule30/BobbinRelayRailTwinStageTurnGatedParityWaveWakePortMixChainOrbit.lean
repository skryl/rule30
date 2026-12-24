import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainPins

/-!
One ordinary orbit per launch. The output of each gate is the right input of its successor.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A fixed launch length k is used for the entire experiment. -/
def raw (X : Seeds) (H : Int) (p : Tape) (k t : Nat) (a : Int) : Table :=
  fun u v z => Rule30.run (edit (X u v) H z p k) t a

theorem visible (X : Seeds) (H : Int) (p : Tape) {j k : Nat} (l : j≤k) (t : Nat) :
    raw X H p k t (↑t+line H j)=sense X H p j t := by
  funext u v z
  exact stable _ _ _ _ l t _ (Int.le_refl _)

/-- At j consecutive sites the right inputs are earlier results. At each
gate the old target has even parity, the change and the new target odd
parity over all preceding inputs and the next center bit. -/
def Cascade (X : Seeds) (H : Int) (t : Nat) :=
  ∀p k,∀j<k,
    let s := t+j
    let a := ↑t+H-↑j
    let f := raw X H p k s
    top j (f a)=true ∧
    top (j+1) (f (a-2))=false ∧
    top (j+1) (fun u v z => f (a-1) u v z || f a u v z)=true ∧
    top (j+1) (raw X H p k (s+1) (a-1))=true ∧
    ∀u v z,Pins (edit (X u v) H z p k) s a (f a u v z) (f (a-1) u v z) (f (a-2) u v z)

variable {X : Seeds} {H : Int} {t : Nat}

theorem cascade (g : Common X H) (e : Begin X H t) : Cascade X H t := by
  intro p k j l s a f
  have h : a=↑s+line H j := by unfold a s line;omega
  have i : a-2=↑s+line H (j+1) := by unfold a s line;omega
  have o : a-1=↑(s+1 : Nat)+line H (j+1) := by omega
  have r : f a=sense X H p j s := by unfold f;rw [h,visible X H p (Nat.le_of_lt l)]
  have m : f (a-1)=mid X H p j s := by
    funext u v z
    unfold f raw mid
    rw [show a-1=↑s+(line H j-1) by omega]
    exact stable _ _ _ _ l _ _ (by unfold line;omega)
  refine ⟨?_,?_,?_,?_,fun _ _ _ => pins _ _ _⟩
  · rw [r];exact (front g e p j).2
  · unfold f
    rw [i,visible X H p l]
    exact (front g e p (j+1)).1 _ (by unfold s;omega)
  · rw [m,r]
    exact (generated X H p j s).trans (front g e p j).2
  rw [o,visible X H p l]
  exact (front g e p (j+1)).2

theorem readAll (g : Common X H) (e : Begin X H t) (p : Tape) (k : Nat) :
    top k (raw X H p k (t+k) (↑t+H-↑k))=true := by
  rw [show ↑t+H-↑k=↑(t+k : Nat)+line H k by unfold line;omega,
    visible X H p (Nat.le_refl _)]
  exact (front g e p k).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
