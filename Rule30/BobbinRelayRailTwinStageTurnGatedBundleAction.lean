import Rule30.BobbinRelayRailTwinStageTurnGatedBundleSource
import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePlate
import Rule30.BobbinRelayRailTwinStageRaceRead

/-!
The rear supplies the live sign to a 713-ray speed record.
The debit and both updated trains refer to the same Rule 30 run.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def store (f : Program) := Rec.concat Race.plus 713 (stock f 0)
def credit (i j : Nat) := i+(j==0).toNat
def time (B : Nat) := 823+15*B
def rayBit (y : Row) (t : Nat) := Rule30.run y t (↑t-712)

variable {x s : Tape} {n i j k B : Nat} {a b : Bool} {f : Program}

theorem sampleAt (x : Tape) (n t : Nat) :
    rayBit (Double.config x n) t=steps x t (n+1119) := by
  rw [rayBit,Double.translate,←run_eq]
  dsimp only [atTime,Cascade.frame]
  congr 1 <;> omega

private theorem append (k j : Nat) (u : Trace) :
    train pulse [] k ++ train pulse u j=train pulse u (j+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [train,List.append_assoc,ih,show j+(k+1)=j+k+1 by omega,train]

theorem delay {r : Trace} (g : 0<k) (v : 2≤j)
    (h : Pair x n (lead b) r (i+k) j) :
    Pair (steps x (15*k)) n (lead b) r i (j+k) ∧ Double.Scheduled x n k := by
  have z := Race.consume g h.forward
  have e := Renew.prefixTrain (r:=k) (AndWave.exactFront h.forward) (by omega)
  have len : (train pulse [] k).length=15*k := by rw [train_len];rfl
  have t : At (steps x (15*k)) n (train pulse [] k) := by rw [At,len];exact e
  have w : At (passes (steps x (15*k)) (train pulse [] k).length) n (train pulse r j) := by
    rw [len,reverse_cancel]
    exact h.backward
  have d := t.extend w
  rw [append] at d
  refine ⟨⟨z,d⟩,t,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le v
  have h' := h.backward
  rw [Nat.add_comm 2 m] at h'
  exact (At.take (a:=Double.phase) (b:=pulse.drop 13++train pulse r m) h').1

namespace Input

theorem transfer (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) :
    Pair (steps x 28) (n+1120) (lead (j != 0)) (terminal (j != 0))
      (52+B+credit i j) (j+reserve (j != 0)) ∧ drop (steps x 28) (n+1120)=s := by
  obtain ⟨q,v⟩ := p.toLoaded.crossing
  obtain ⟨w,t⟩ := Stage.unpack v
  have g := (Race.one (p:=true) (by omega) q.forward v).1
  have e : B+i+19+Race.gain true (j != 0)=52+B+credit i j := by
    cases j <;> simp [Race.gain,credit] <;> omega
  rw [e] at g
  have y := (Double.ready (Double.runs p.ends.back p.fixed) p.supply).1
  exact ⟨⟨g,carries p.extended (joinPlate p.fixed y w)⟩,t⟩

theorem creditRead (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) :
    Seen x (808+15*B) (n+1120) ⟨credit i j,j != 0⟩ := by
  have e := sample (j:=52+B) (a:=⟨credit i j,j != 0⟩) (by omega) p.transfer.1.forward
  rw [show 808+15*B=28+15*(52+B) by omega]
  constructor
  · intro r l
    rw [Nat.add_assoc 28,steps_add]
    exact e.1 r l
  rw [Nat.add_assoc 28,Nat.add_assoc 28,steps_add]
  exact e.2

theorem debit (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) :
    rayBit (Double.config x n) (808+15*B)=false ↔ i=0 ∧ j≠0 := by
  have e := p.creditRead.1 0 (Nat.zero_le _)
  change steps x (808+15*B+15*0) (n+1120-1)=(0 != credit i j) at e
  rw [Nat.mul_zero,Nat.add_zero,show n+1120-1=n+1119 by omega] at e
  rw [sampleAt,e]
  cases j <;> simp [credit] <;> omega

theorem pending (p : Input x n (B+i) j a (Rec.concat Race.plus 713 s)) (l : Rear.cost j≤i) :
    Pair (steps x (time B)) (n+1120) (lead (j != 0)) (terminal (j != 0))
      (i-Rear.cost j) (j+reserve (j != 0)+(53+B)) ∧
    Double.Scheduled (steps x 28) (n+1120) (53+B) := by
  have h := p.transfer.1
  rw [show 52+B+credit i j=i-Rear.cost j+(53+B) by
    cases j <;> simp [credit,Rear.cost] at l ⊢ <;> omega] at h
  rw [show time B=28+15*(53+B) by unfold time;omega,steps_add]
  exact delay (by omega) (by unfold reserve;split <;> omega) h

theorem retain (p : Input x n (B+i) j a (store f)) (l : Rear.cost j≤i) :
    Pair (steps x (time B)) (n+1120) (lead (j != 0)) (terminal (j != 0))
      (i-Rear.cost j) (j+reserve (j != 0)+(53+B)) ∧
    Placed (steps x (time B)) (n+1120) (Rear.value (i-Rear.cost j) j) f := by
  obtain ⟨u,t⟩ := p.pending l
  refine ⟨u,by omega,u.forward,?_⟩
  rw [show time B=28+15*(53+B) by unfold time;omega,steps_add]
  exact t.restore p.transfer.2

end Input

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
