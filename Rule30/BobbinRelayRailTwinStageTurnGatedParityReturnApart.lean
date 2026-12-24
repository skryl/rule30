import Rule30.BobbinRelayRailTwinStageTurnGatedParityReturnClock

/-!
Two inferred stage lengths give the same total width only at the expense of
a shift in clock phase. One common first-stage pin rules that shift out.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Tested (x : Tape) (k m p : Nat) :=
  ∀v≤k,∀r≤132*v,
    steps x (15*rate k m+p+15*r) (Stage.ray v)=(r != 132*v)

variable {x y : Tape} {k m l q p : Nat}

theorem earlier (u : Tested x k m p) (v : Tested y l q p)
    (h : ∀z<Reread.depthAt k m,x z=y z)
    (g : Reread.depthAt k m=Reread.depthAt l q)
    (a : q≤34*l) : rate l q≤rate k m := by
  apply Nat.le_of_not_gt
  intro t
  have f : l≤k ∧ rate l q-rate k m≤132*l := by
    unfold Reread.depthAt Turn.last Stage.ray at g
    unfold rate at *
    omega
  let i := 132*l-(rate l q-rate k m)
  have d : i<132*l := by unfold i;omega
  have z := u l f.1 (132*l) (Nat.le_refl _)
  have w := v l (Nat.le_refl _) i (by omega)
  have r : 15*rate k m+p+15*(132*l)=15*rate l q+p+15*i := by unfold i;omega
  rw [through h _ _ (by unfold Reread.depthAt Turn.last Stage.ray;omega),
    r,w,bne_self_eq_false,bne_iff_ne.mpr (Nat.ne_of_lt d)] at z
  contradiction

theorem apart (u : Tested x k m p) (v : Tested y l q p)
    (h : ∀z<Reread.depthAt k m,x z=y z)
    (g : Reread.depthAt k m=Reread.depthAt l q)
    (a : m≤34*k) (b : q≤34*l) : k=l ∧ m=q := by
  have r := earlier u v h g b
  have e := earlier v u (fun z t => (h z (by rwa [g])).symm) g.symm a
  have f := Nat.le_antisymm r e
  unfold Reread.depthAt Turn.last Stage.ray at g
  unfold rate at f
  omega

theorem determined {N M i j r s : Nat} {c f : Bool} (u : i≤N) (v : j≤N) (a : r≤M) (b : s≤M)
    (h : base N i j c=base M r s f) :
    c=f ∧ pre N i j=pre M r s ∧ post N i j=post M r s := by
  obtain ⟨bc,cf,mq,g,y⟩ := compare u v a b h
  have first : Tested (ancestor N i j c) (pre N i j) (post N i j) (pad j c) :=
    fun _ e _ l => clock u v c e l
  have second : Tested (ancestor M r s f) (pre M r s) (post M r s) (pad s f) :=
    fun _ e _ l => clock a b f e l
  have t : pad j c=pad s f := by rw [pad,pad,bc,cf,mq]
  rw [t] at first
  exact ⟨cf,apart first second y g (balance u v).2.1 (balance a b).2.1⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery
