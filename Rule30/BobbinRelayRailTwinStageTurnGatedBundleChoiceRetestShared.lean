import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceRetestCausal
import Rule30.BobbinRelayRailStock

/-!
Uniform initial row and shared contacts. Equal initially positive rear
flags select identical debits. The subsequent zero tests can disagree.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Retest

variable {x s : Tape} {n i j B m k r d N : Nat} {a b : Bool}

def initial (N i j m : Nat) :=
  Double.config (Reread.exactTape N i j (wire m material)) (Reread.sizeAt N i j)

theorem inlet (p : Reread.Ready x n (B+i) j a (stock m s)) :
    drop x (cut n m)=Repeat.unscan Double.phase s := by
  obtain ⟨u,t⟩ := staged p
  have h := u.rear
  obtain ⟨k,z⟩ := Nat.exists_eq_add_of_le
    (show 2≤behind m+update j m by unfold behind;omega)
  rw [←Choice.bitTrain,z,Nat.add_comm 2 k] at h
  have e : trace (steps x 28) (cut n m) 28=Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++
      train pulse (Flip.mark (j==0)) k) h).1
  rw [←t,Repeat.before,e,Repeat.unpacked]

theorem west (p : Reread.Ready x n (B+i) j a (wire m material))
    (l : Rear.cost j≤i) (v : Rear.cost j*m≤j) (u : 2*(depth m+1)≤r) :
    x (cut n m+104+r)=steps material (depth m+1) r := by
  have h := (restart p l v).2
  have e : steps (output x m) (depth m+1)=x := by rw [(rewind x m).2,cancel]
  exact (congrFun e.symm _).trans
    (Rail.shifted (n:=cut n m+104) (m:=0) (y:=material) (fun i _ => congrFun h i)
      (depth m+1) _ (by omega))

theorem common (p : Reread.Ready x n (B+i) j a (wire m material))
    (u : 2*(depth m+1)≤r) :
    Double.config x n (-↑(6708+1687*m+r : Nat))=steps material (depth m+1) r := by
  have q := Reread.pair false (wire m material)
  have h := west q (by decide) (by simp [Rear.cost]) u
  rw [Double.config,RingScan.row,if_neg (by omega),
    show (-(-↑(6708+1687*m+r : Nat)-↑(n+407 : Nat)):Int).toNat=cut n m+(104+r)
      by unfold cut;omega,←h,Nat.add_assoc (cut (Reread.depthAt 1 0) m)]
  exact congrFun ((inlet p).trans (inlet q).symm) _

theorem periodic (p : Reread.Ready x n (B+i) j a (wire m material))
    (u : 2*(depth m+1)≤r) :
    Double.config x n (-↑(6708+1687*m+(1687+r) : Nat))=
      Double.config x n (-↑(6708+1687*m+r : Nat)) := by
  rw [common p (by omega),common p u]
  apply Rail.shifted (m:=0) _ _ _ (by omega)
  intro q _
  rw [material,Stage.periodic,Stage.periodic,show (1687+q)%1687=q%1687 by omega]

theorem shared (u : i≤N) (w : j≤N) (m : Nat) :
    let y := initial N i j m
    let B := Reread.bias N
    let d := budget N
    (rayBit y (808+15*B)=false ↔ i=0 ∧ j≠0) ∧
    (Rear.cost j≤i → Rear.cost j*m≤j →
      (∀r≤i-Rear.cost j,bit y m (frontTime B m r)=(r != i-Rear.cost j)) ∧
      (∀r≤update j m,bit y m (rearTime d m r)=(r==update j m)) ∧
      sample y (event d m) (port m)=flag j m ∧
      ∀k r,r≤gain j m k →
        event d m<time d m k r ∧ sample y (time d m k r) (ray m k)=(r==gain j m k)) := by
  have p := Reread.square u w (wire m material)
  obtain ⟨d,t⟩ := sized u w
  exact ⟨p.toInput.debit,fun l v => ⟨fun _ h => frontRead p l h,fun _ h => rearRead p h d t,
    signal p l v d,fun k r h => ⟨later _ _ _ (by cases y : flag j m <;> simp [gain,y] at h <;> omega),
      read p l v d h⟩⟩⟩

theorem pair (b : Bool) (s : Tape) :
    Reread.Ready (Reread.tape false b 1 0 31 s) (Reread.depthAt 1 0)
      (786+1) (if b then 2 else 1) false s := by
  have t := Reread.prepared false b 1 0 31 (by cases b <;> decide) s
  cases b <;> exact t

theorem separate (b : Bool) (u : Reread.depthAt 1 0+7011≤d) :
    let y := Double.config (Reread.tape false b 1 0 31 (wire 1 material)) (Reread.depthAt 1 0)
    sample y (event d 1) (port 1)=(!b) ∧
    ∀k r,r≤(!b).toNat*k → sample y (time d 1 k r) (ray 1 k)=(r==(!b).toNat*k) := by
  have p := pair b (wire 1 material)
  have l : Rear.cost (if b then 2 else 1)≤1 := by cases b <;> decide
  have v : Rear.cost (if b then 2 else 1)*1≤(if b then 2 else 1) := by cases b <;> decide
  cases b <;> exact ⟨signal p l v u,fun _ _ h => read p l v u h⟩

end Retest

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
