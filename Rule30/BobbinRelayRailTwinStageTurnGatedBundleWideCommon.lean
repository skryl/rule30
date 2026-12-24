import Rule30.BobbinRelayRailTwinStageTurnGatedBundleWideRead

/-!
Common western stock, a sample pair and the post-guard front stream.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Reread

variable {x s : Tape} {n B i j k : Nat} {a b c : Bool} {f : Program}

namespace Ready

theorem common (p : Ready x n (B+i) j a (wire c (stock f 0))) (k r : Nat) :
    Double.config x n (-↑(908+1958*k+r : Nat))=
      Repeat.unscan Double.phase (stock f k) r := by
  obtain ⟨q,t⟩ := p.across
  have u : Double.Scheduled (steps x 28) (n+1315) 0 := by
    refine ⟨rfl,?_⟩
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le
      (show 2≤j+reserve (j != 0)+3 by omega)
    have h := q.backward
    rw [e,Nat.add_comm 2 m] at h
    exact (At.take (a:=Double.phase) (b:=pulse.drop 13++
      train pulse (residual (j != 0) c) m) h).1
  obtain ⟨z,d⟩ := u.all t k
  have e : trace (steps x 28) (n+1315+1958*k) 28=Double.phase := z.earlier
  rw [Double.config,RingScan.row,if_neg (by omega),
    show (-(-↑(908+1958*k+r : Nat)-↑(n+407 : Nat)):Int).toNat=n+1315+1958*k+r by omega,
    ←d,Repeat.before,e,Repeat.unpacked]
  rfl

theorem periodic (p : Ready x n (B+i) j a (wire c (stock f 0))) {m l : Nat}
    (same : ∀r,f (m+l+r)=f (m+r)) (r : Nat) :
    Double.config x n (-↑(908+1958*(m+l)+r : Nat))=
      Double.config x n (-↑(908+1958*m+r : Nat)) := by
  have t : stock f (m+l)=stock f m := by
    funext k
    rw [stock,stock,same]
  rw [p.common,p.common,t]

theorem stream (p : Ready x n (B+i) j a (wire c (stock f 0))) (l : Rear.cost j≤i)
    (v : Legal ⟨i-Rear.cost j,c⟩ f k) :
    Seen x (finish B+1365*k) (n+1315+1958*k) (stateAt ⟨i-Rear.cost j,c⟩ f k) := by
  obtain ⟨u,t⟩ := (p.placed l).read v
  constructor
  · intro r h
    rw [Nat.add_assoc (finish B),steps_add]
    exact u r h
  rw [Nat.add_assoc (finish B),Nat.add_assoc (finish B),steps_add]
  exact t

end Ready

theorem pair (b : Bool) (s : Tape) :
    Ready (tape false b 1 0 32 s) (depthAt 1 0) (787+1) (if b then 1 else 0) false s := by
  have t := prepared false b 1 0 32 (by cases b <;> decide) s
  cases b <;> exact t

theorem small (b c : Bool) (s : Tape) :
    let y := Double.config (tape false b 1 0 32 (wire c s)) (depthAt 1 0)
    Rule30.run y 12629 11916=b ∧ Rule30.run y 12631 11915=(b ^^ c) := by
  have t := (pair b (wire c s)).signal (by cases b <;> decide)
  cases b <;> exact t

end Reread

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
