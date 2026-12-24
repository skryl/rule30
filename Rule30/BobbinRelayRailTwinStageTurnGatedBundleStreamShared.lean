import Rule30.BobbinRelayRailTwinStageTurnGatedBundleStreamRead

/-!
A common exterior and shared coordinates for the command selected
from the live rear count and every later register value.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Tape} {n B i j k r D N : Nat} {a : Bool} {f : Twin.Program} {v : Nat → Twin.Reg}

def remaining (f : Twin.Program) (k : Nat) := drop (Twin.load f) (2619*k)
def budget (N : Nat) := 14781+293200*N
def initial (N i j : Nat) (f : Twin.Program) :=
  Reread.initial N i j true (supply (Twin.load f))

theorem commonStock (p : Reread.Ready x n (B+i) j a (stock f)) (k r : Nat) :
    Double.config x n (-↑(2595+2619*k+r : Nat))=
      Repeat.unscan Double.phase (remaining f k) r := by
  have v := (visit p k).2
  rw [show 35+j+Twin.total Twin.delta f k=33+j+Twin.total Twin.delta f k+2 by omega] at v
  have e : trace (steps x 28) (cut n k) 28=Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++
      Short.line (33+j+Twin.total Twin.delta f k)) v).1
  have d : drop (steps x 28) (cut n k)=remaining f k := by
    rw [cut,Rec.split,(transfer p).2.2,remaining]
  rw [Double.config,RingScan.row,if_neg (by omega),
    show (-(-↑(2595+2619*k+r : Nat)-↑(n+407 : Nat)):Int).toNat=cut n k+r by unfold cut;omega,
    ←d,Repeat.before,e,Repeat.unpacked]
  rfl

theorem periodic (p : Reread.Ready x n (B+i) j a (stock f)) {l m : Nat}
    (same : ∀r,f (m+l+r)=f (m+r)) (r : Nat) :
    Double.config x n (-↑(2595+2619*(m+l)+r : Nat))=
      Double.config x n (-↑(2595+2619*m+r : Nat)) := by
  have t : remaining f (m+l)=remaining f m := by
    funext k
    have e (m : Nat) : remaining f m k=Twin.word (f (m+k/2619)) (k%2619) := by
      rw [remaining,drop,Twin.load,show (2619*m+k)/2619=m+k/2619 by omega,
        show (2619*m+k)%2619=k%2619 by omega]
    rw [e,e,same]
  rw [commonStock p,commonStock p,t]

theorem sized (u : i≤N) (w : j≤N) :
    Reread.sizeAt N i j+3002≤budget N ∧ 526+15*j≤budget N := by
  obtain ⟨z,_⟩ := Reread.sized u w
  unfold Reread.budget at z
  unfold budget
  omega

theorem shared (u : i≤N) (w : j≤N) (f : Twin.Program) :
    let y := initial N i j f
    let B := Reread.bias N
    (rayBit y (808+15*B)=false ↔ i=0 ∧ j≠0) ∧
    (∀v k,Correct i j f v k →
      Rule30.run y (824+15*B) (111+15*(B:Int))=((v 0).1==0) ∧
      (∀r≤(v k).1,bit y k (frontTime B k r)=(r != (v k).1)) ∧
      (∀r≤(v k).2,bit y k (rearTime (budget N) k r)=(r==(v k).2))) := by
  have p := Reread.square u w (stock f)
  obtain ⟨d,e⟩ := sized u w
  refine ⟨p.toInput.debit,fun v k h => ⟨?_,fun _ l => front p h l,fun _ l => rear p h l d e⟩⟩
  obtain ⟨a,q⟩ := (selected _ _ _).mp h.1
  rw [q]
  exact (p.signal a).1

theorem pair (b : Bool) (f : Twin.Program) :
    Reread.Ready (Reread.tape false b 1 0 32 (stock f)) (Reread.depthAt 1 0)
      (787+1) (if b then 1 else 0) false (stock f) := Reread.pair _ _

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Stream
