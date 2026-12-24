import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainFront

/-!
All eight physical input triples occur at each operation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A literal triple at a particular time, right input first. -/
def Pins (x : Row) (t : Nat) (a : Int) (r m l : Bool) :=
  Rule30.run x t a=r ∧ Rule30.run x t (a-1)=m ∧ Rule30.run x t (a-2)=l ∧
    Rule30.run x (t+1) (a-1)=(l ^^ (m || r))

theorem pins (x : Row) (t : Nat) (a : Int) : Pins x t a
    (Rule30.run x t a) (Rule30.run x t (a-1)) (Rule30.run x t (a-2)) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [Rule30.run,Rule30.step,localRule,show a-1-1=a-2 by omega,
    show a-1+1=a by omega]

theorem freePins (x : Row) (H : Int) (z p : Tape) (j t : Nat) (m l : Bool) :
    ∃b c : Bool, Pins (edit x H (setBit z j b) (setBit p j c) (j+1)) t (↑t+line H j)
      (Rule30.run (edit x H z p j) t (↑t+line H j)) m l := by
  let y := edit x H z p j
  let M := line H j-1
  let L := line H (j+1)
  let b := Rule30.run y t (↑t+M) ^^ m
  let w := toggle y M b
  let c := Rule30.run w t (↑t+L) ^^ l
  refine ⟨b,c,?_⟩
  rw [fresh]
  have g := pins (toggle w L c) t (↑t+line H j)
  have a := invert y M b t
  have d := invert w L c t
  have u : L<M := by unfold L M line;omega
  have v : M<line H j := by unfold M;omega
  have q : ↑t+line H j-2=↑t+L := by unfold L line;omega
  have cancel (a b : Bool) : (a ^^ (a ^^ b))=b := by cases a <;> cases b <;> rfl
  have e : Rule30.run w t (↑t+M)=m := a.1.trans (cancel _ _)
  have i : Rule30.run (toggle w L c) t (↑t+L)=l := d.1.trans (cancel _ _)
  rw [q,show ↑t+line H j-1=↑t+M by unfold M;omega,i,d.2 _ (by omega),
    d.2 _ (by omega),e,show Rule30.run w t (↑t+line H j)=Rule30.run y t (↑t+line H j)
      from a.2 _ (by omega)] at g
  exact g

variable {X : Seeds} {H : Int} {t : Nat}

theorem allEight (g : Common X H) (e : Begin X H t) (p : Tape) (j : Nat)
    (r m l : Bool) :
    ∃u v z c,Pins (edit (X u v) H z (setBit p j c) (j+1))
      (t+j) (↑t+H-↑j) r m l := by
  obtain ⟨u,v,z,a⟩ := top_both (front g e p j).2 r
  obtain ⟨b,c,w⟩ := freePins (X u v) H z p j (t+j) m l
  refine ⟨u,v,setBit z j b,c,?_⟩
  rw [←a,show ↑t+H-↑j=↑(t+j : Nat)+line H j by unfold line;omega]
  exact w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
