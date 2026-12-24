import Rule30.BobbinRelayRailTwinStageTurnGatedBundleRead

/-!
For an entire input square, observe both results at the same cut,
with one shared sequence of sample dates for each register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def budget (N : Nat) := 9406+293200*N
def initial (N i j : Nat) (s : Tape) := Double.config (exactTape N i j s) (sizeAt N i j)

variable {x s : Tape} {n i j k B N : Nat} {a b : Bool} {f : Program}

theorem sized (u : i≤N) (v : j≤N) : sizeAt N i j+1120≤budget N ∧ 1055+15*bias N≤budget N := by
  unfold sizeAt depthAt last Stage.ray Double.Exact.pre Double.Exact.post budget bias Double.Exact.bias
  omega

theorem shared (u : i≤N) (v : j≤N) (s : Tape) :
    let y := initial N i j (Rec.concat Race.plus 713 s)
    (rayBit y (808+15*bias N)=false ↔ i=0 ∧ j≠0) ∧
    (Rear.cost j≤i →
      (∀r≤i-Rear.cost j,rayBit y (time (bias N)+15*r)=(r != i-Rear.cost j)) ∧
      (∀r≤j,rayBit y (dateAt (budget N) r)=(r==j))) := by
  have p := square u v (Rec.concat Race.plus 713 s)
  obtain ⟨d,w⟩ := sized u v
  exact ⟨p.debit,fun l => ⟨fun _ h => p.frontRead l h,fun _ h => p.rearRead l h d w⟩⟩

theorem pair (b : Bool) (s : Tape) :
    Input (tape false b 1 0 32 s) (depthAt 1 0) (598+1) (if b then 1 else 0) false s := by
  have t := prepared false b 1 0 32 (by cases b <;> decide) s
  cases b <;> exact t

namespace Input

theorem common (p : Input x n (B+i) j a (store f)) (k r : Nat) :
    Double.config x n (-↑(713+1958*k+r : Nat))=
      Repeat.unscan Double.phase (stock f k) r := by
  obtain ⟨q,t⟩ := p.transfer
  have u : Double.Scheduled (steps x 28) (n+1120) 0 := by
    refine ⟨rfl,?_⟩
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le
      (show 2≤j+reserve (j != 0) by unfold reserve;split <;> omega)
    have h := q.backward
    rw [e,Nat.add_comm 2 m] at h
    exact (At.take (a:=Double.phase) (b:=pulse.drop 13++
      train pulse (terminal (j != 0)) m) h).1
  obtain ⟨z,d⟩ := u.all t k
  have e : trace (steps x 28) (n+1120+1958*k) 28=Double.phase := z.earlier
  rw [Double.config,RingScan.row,if_neg (by omega),
    show (-(-↑(713+1958*k+r : Nat)-↑(n+407 : Nat)):Int).toNat=n+1120+1958*k+r by omega,
    ←d,Repeat.before,e,Repeat.unpacked]
  rfl

theorem periodic (p : Input x n (B+i) j a (store f)) {m l : Nat}
    (same : ∀r,f (m+l+r)=f (m+r)) (r : Nat) :
    Double.config x n (-↑(713+1958*(m+l)+r : Nat))=
      Double.config x n (-↑(713+1958*m+r : Nat)) := by
  have t : stock f (m+l)=stock f m := by
    funext k
    rw [stock,stock,same]
  rw [p.common,p.common,t]

theorem revisit (p : Input x n (B+i) j a (store f)) (l : Rear.cost j≤i)
    (u : f 0=⟨false,false⟩) :
    Seen x (time B+1365) (n+3078) ⟨i-Rear.cost j,true⟩ := by
  have e : Legal (Rear.value (i-Rear.cost j) j) f 1 := by
    intro k hk
    rw [show k=0 by omega,stateAt,u]
    simp [Value.enabled,Value.credit,Value.first,Value.last]
  have h := (p.retain l).2.read e
  rw [show stateAt (Rear.value (i-Rear.cost j) j) f 1=⟨i-Rear.cost j,true⟩ by
    rw [stateAt,stateAt,u,Rear.value];exact (Value.table _ _).1] at h
  obtain ⟨h,v⟩ := h
  constructor
  · intro r g
    rw [Nat.add_assoc (time B),steps_add]
    exact h r g
  rw [Nat.add_assoc (time B),Nat.add_assoc (time B),steps_add]
  exact v

end Input

theorem small (b : Bool) (s : Tape) :
    let y := Double.config (tape false b 1 0 32 (Rec.concat Race.plus 713 s)) (depthAt 1 0)
    Rule30.run y 9778 9066=true ∧ Rule30.run y 9793 9081=(!b) := by
  have p := pair b (Rec.concat Race.plus 713 s)
  refine ⟨?_,?_⟩
  · have h := p.debit
    simp only [show (1=0) = False by decide,false_and,iff_false] at h
    have t (u : Bool) (z : u≠false) : u=true := by
      cases u
      · exact False.elim (z rfl)
      rfl
    exact t _ h
  have e := p.frontRead (by cases b <;> decide) (Nat.zero_le _)
  cases b <;> exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
