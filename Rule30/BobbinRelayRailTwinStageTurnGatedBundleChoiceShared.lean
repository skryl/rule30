import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRead

/-!
One periodic Rule 30 row per input, shared sites for every return and
a direct observation of the live front guard before the repeated selector.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n B i j m r d N : Nat} {a : Bool}

def budget (N : Nat) := 18790+293200*N
def initial (N i j : Nat) :=
  Reread.initial N i j false (Rec.concat bits.testBit 635 material)

theorem sized (u : i≤N) (w : j≤N) :
    Reread.sizeAt N i j+7011≤budget N ∧ 885+15*j≤budget N := by
  obtain ⟨z,_⟩ := Reread.sized u w
  unfold Reread.budget at z
  unfold budget
  omega

theorem persistent (p : Reread.Ready x n (B+i) j a (layout material)) (m : Nat) :
    Reread.Ready x n (B+i) j a (stock m material) := by
  rw [stock,copies,material,Stage.fixed]
  exact p

theorem common (p : Reread.Ready x n (B+i) j a (layout material)) (m r : Nat) :
    Double.config x n (-↑(1543+1687*m+r : Nat))=
      Repeat.unscan Double.phase material r := by
  obtain ⟨u,t⟩ := transfer p
  have h : Retained (steps x 28) (n+1950) (B+91+credit i j) (22+j+3*Rear.cost j) (j==0) :=
    ⟨AndWave.exactFront u.forward,by rw [←Choice.bitTrain];exact u.backward⟩
  have q : drop (steps x 28) (n+1950)=copies m material := by
    rw [copies,material,Stage.fixed]
    exact t
  obtain ⟨v,c⟩ := travel (by omega) (by omega) h q
  obtain ⟨k,z⟩ := Nat.exists_eq_add_of_le
    (show 2≤22+j+3*Rear.cost j+(11+(j==0).toNat)*m by omega)
  have e := v.rear
  rw [←Choice.bitTrain,z,Nat.add_comm 2 k] at e
  have f : trace (steps x 28) (n+1950+1687*m) 28=Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++
      train pulse (Flip.mark (j==0)) k) e).1
  rw [Double.config,RingScan.row,if_neg (by omega),
    show (-(-↑(1543+1687*m+r : Nat)-↑(n+407 : Nat)):Int).toNat=n+1950+1687*m+r by omega,
    ←c,Repeat.before,f,Repeat.unpacked]
  rfl

theorem shared (u : i≤N) (w : j≤N) :
    let y := initial N i j
    let B := Reread.bias N
    (rayBit y (808+15*B)=false ↔ i=0 ∧ j≠0) ∧
    (∀m r,y (-↑(1543+1687*m+r : Nat))=Repeat.unscan Double.phase material r) ∧
    (Rear.cost j≤i →
      Rule30.run y (824+15*B) (111+15*(B:Int))=(i-Rear.cost j==0) ∧
      ∀m,(∀r≤i-Rear.cost j,bit y m (frontTime B m r)=(r != i-Rear.cost j)) ∧
         (∀r≤update j m,bit y m (rearTime (budget N) m r)=(r==update j m)) ∧
         bit y m (markTime (budget N) m (update j m))=(j != 0)) := by
  have p := Reread.square u w (layout material)
  obtain ⟨d,t⟩ := sized u w
  exact ⟨p.toInput.debit,common p,fun l => ⟨(p.signal l).1,fun m =>
    ⟨fun _ h => frontRead (persistent p m) l h,fun _ h => rearRead (persistent p m) h d t,
      markRead (persistent p m) d t⟩⟩⟩

theorem pair (b : Bool) :
    Reread.Ready (Reread.tape false b 1 0 32 (layout material)) (Reread.depthAt 1 0)
      (787+1) (if b then 1 else 0) false (layout material) := Reread.pair _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
