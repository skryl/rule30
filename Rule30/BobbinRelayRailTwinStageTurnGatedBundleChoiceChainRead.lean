import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSource

/-!
Early controls are exposed in reverse stage order, debit sites in
forward stage order. The two samples of the rear sign agree.
The fixed debit schedule compares the original unary inputs.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

variable {n B i j r k : Nat} {f : Tape → Tape}

def control (y : Row) (k r : Nat) := see y k r 0 128
def debitAt (y : Row) (B k r : Nat) := see y k r (808+15*base B r) 1119
def guardAt (y : Row) (B k r : Nat) := see y k r (824+15*base B r) 1120
def countAt (y : Row) (B k r z : Nat) := see y k r (808+15*level B r+15*z) 1119
def markAt (y : Row) (B k r z : Nat) := see y k r (808+15*level B r+15*z+5) 1118

def payload (k r : Nat) := if k-r=0 then material else copies 4 bridge

theorem loaded (k r : Nat) : tailAt k r=layout (payload k r) := by
  unfold tailAt payload
  split <;> rfl

theorem sign (p : Supports f n B i j) (u : r≤k) :
    control (row f n k) k r=(j-r != 0) := by
  have h := funded p r (tailAt k r)
  rw [control,sight _ _ _ _ u (by decide)]
  exact (Double.contact (Double.runs h.ends.back h.fixed) h.supply).1

theorem counts (p : Supports f n B i j) (u : r≤k) :
    let c := credit (value i j r) (j-r)
    (∀z≤c, countAt (row f n k) B k r z=(z != c)) ∧
    markAt (row f n k) B k r c=(j-r != 0) := by
  have b : Reread.Ready (build f n r (tailAt k r)) (stop n r) (level B r+value i j r)
      (j-r) false (layout (payload k r)) := by rw [←loaded];exact funded p r _
  have t := b.toInput.creditRead
  constructor
  · intro z l
    rw [countAt,sight _ _ _ _ u (by decide)]
    exact t.1 z l
  rw [markAt,sight _ _ _ _ u (by decide)]
  exact t.2

theorem decision (p : Supports f n B i j) (u : r≤k) (l : min j r≤i) :
    debitAt (row f n k) B k r=false ↔ r=i ∧ i<j := by
  have b : Reread.Ready (build f n r (tailAt k r)) (stop n r) (base B r+(i-min j r))
      (j-r) false (layout (payload k r)) := by rw [←loaded];exact admitted p l _
  have t := b.toInput.debit
  rw [Bundle.sampleAt] at t
  rw [debitAt,sight _ _ _ _ u (by decide),t]
  omega

theorem changed (p : Supports f n B i j) (u : r≤k) (l : min j (r+1)≤i) :
    guardAt (row f n k) B k r=(i-min j (r+1)==0) := by
  have v : min j r≤i := by omega
  have b : Reread.Ready (build f n r (tailAt k r)) (stop n r) (base B r+(i-min j r))
      (j-r) false (layout (payload k r)) := by rw [←loaded];exact admitted p v _
  have t := (b.contacts ((before v).mp l)).1
  rw [←steps_add,time,show 823+15*base B r+1=824+15*base B r by omega] at t
  rw [guardAt,sight _ _ _ _ u (by decide),t]
  apply congrArg (fun a : Nat => a==0)
  by_cases g : j≤r
  · rw [Nat.sub_eq_zero_of_le g];simp [Rear.cost];omega
  obtain ⟨c,g⟩ := Nat.exists_eq_succ_of_ne_zero (show j-r≠0 by omega)
  rw [g];simp [Rear.cost];omega

/-- The first low debit, with no assumption about later samples. -/
theorem first (p : Supports f n B i j) (u : r≤k) :
    ((∀a<r, debitAt (row f n k) B k a=true) ∧ debitAt (row f n k) B k r=false) ↔
      r=i ∧ i<j := by
  constructor
  · rintro ⟨safe,h⟩
    have l : min j r≤i := by
      by_cases b : min j r≤i
      · exact b
      have t := (decision p (k:=k) (r:=i) (by omega) (by omega)).mpr ⟨rfl,by omega⟩
      rw [safe i (by omega)] at t
      contradiction
    exact (decision p u l).mp h
  rintro ⟨rfl,b⟩
  refine ⟨?_,(decision p u (by omega)).mpr ⟨rfl,b⟩⟩
  intro a h
  exact Bool.ne_false_iff.mp (fun e =>
    Nat.ne_of_lt h ((decision p (k:=k) (r:=a) (by omega) (by omega)).mp e).1)

theorem compare (p : Supports f n B i j) (k : Nat) :
    (∃r≤k, debitAt (row f n k) B k r=false) ↔ i<j ∧ i≤k := by
  constructor
  · rintro ⟨r,u,h⟩
    by_cases v : min j r≤i
    · have t := (decision p u v).mp h
      omega
    omega
  rintro ⟨v,u⟩
  exact ⟨i,u,(decision p u (by omega)).mpr ⟨rfl,v⟩⟩

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
