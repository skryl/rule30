import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainPatch

/-!
Mixed evaluation with reusable commands or literal fresh-bit dependence, at every width.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- One exact command experiment, or a new chain of raw material
bits starting at its AND. The latter edits can override later commands. -/
def Program (X : Seeds) (o d : Int) (s : Nat) (f : Plan) (m : Nat) :=
  let H := head o d s
  Computes X o d s f m ∧
  Common X H ∧ Begin X H (s+5) ∧ Cascade X H (s+5) ∧
  ∀p k,top k (raw X H p k (s+5+k) (o-↑(s+5+k : Nat)+(d+3)))=true

variable {x : Row} {o : Int} {T n N u : Nat}

theorem programAt (h : Drifted x o T) (l : 1≤N)
    (g : pause N n (address x o T n)≤u) (r : Nat) :
    ∃e≤2,∀i<n,∃a b,Write.Opposite b a n i ∧ ∀c f m,
      Program (rows x o T n N r (u+e) c a b f m) (origin N)
        (address x o T n) (date N r+(u+e)) f m := by
  obtain ⟨e,v,s⟩ := choices h l g r
  refine ⟨e,v,?_⟩
  intro i w
  obtain ⟨a,b,q,t⟩ := s i w
  refine ⟨a,b,q,?_⟩
  intro c f m
  unfold Program
  intro H
  have y : pause N n (address x o T n)≤u+e := by omega
  have j := arrival (zone h l y r c a b f m) (penultimate h l y r c a b f m) (t c f m)
  refine ⟨t c f m,j.1,j.2,cascade j.1 j.2,?_⟩
  intro p k
  have z := readAll j.1 j.2 p k
  rw [show origin N-↑(date N r+(u+e)+5+k : Nat)+(↑(address x o T n)+3)=
    ↑(date N r+(u+e)+5 : Nat)+H-↑k by unfold H head intercept;omega]
  exact z

def require (z : Tape) : Plan := fun j a => a && z j

theorem allInputs (z : Tape) (b : Bool) (j : Nat) :
    result b (require z) j=true ↔ b=true ∧ ∀k<j,z k=true := by
  induction j with
  | zero => simp [result]
  | succ j ih =>
    rw [result,require,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨⟨u,v⟩,w⟩
      refine ⟨u,?_⟩
      intro k l
      rcases Nat.eq_or_lt_of_le (show k≤j by omega) with rfl|e
      · exact w
      exact v k e
    rintro ⟨a,x⟩
    exact ⟨⟨a,fun k v => x k (by omega)⟩,x _ (by omega)⟩

theorem accepts {X : Seeds} {o d : Int} {s m : Nat} {z : Tape}
    (h : Computes X o d s (require z) m) (u v : Bool) (j : Nat) (l : j≤m) :
    rail (X u v) o (s+length j) (d+3)=true ↔ u=true ∧ v=true ∧ ∀i<j,z i=true := by
  have a : rail (X u v) o (s+length j) (d+3)=result (u && v) (require z) j :=
    congrArg Block.y (h u v j l)
  rw [a,allInputs,Bool.and_eq_true,and_assoc]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
