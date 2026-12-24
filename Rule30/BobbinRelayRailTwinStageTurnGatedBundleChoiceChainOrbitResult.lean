import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitRead

/-! A comparison with no chosen depth. The two exact counter traces continue after a refused debit. A raw low debit has meaning up to the first refusal. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

variable {f : Tape → Tape} {n B i j r : Nat}

def firstLow (y : Row) (r : Nat) := (∀a<r, debit y a=true) ∧ debit y r=false

theorem refusal (p : Supports f n B i j) (r : Nat) :
    firstLow (launch f n B j) r ↔ r=i ∧ i<j := by
  unfold firstLow
  rw [←Chain.first p (k:=r+1) (Nat.le_succ r),paid p (Nat.lt_succ_self r)]
  exact and_congr (forall_congr' fun a => forall_congr' fun h => by
    rw [paid p (show a<r+1 by omega)]) Iff.rfl

theorem rejected (p : Supports f n B i j) :
    (∃r, debit (launch f n B j) r=false) ↔ i<j := by
  constructor
  · rintro ⟨r,h⟩
    rw [paid p (Nat.lt_succ_self r)] at h
    exact ((Chain.compare p (r+1)).mp ⟨r,Nat.le_succ r,h⟩).1
  intro h
  exact ⟨i,((refusal p i).mpr ⟨rfl,h⟩).2⟩

theorem balance (p : Supports f n B i j) (v : min j (r+1)≤i) :
    guard (launch f n B j) r=(i-min j (r+1)==0) := by
  rw [guarded p (Nat.lt_succ_self r),Chain.changed p (Nat.le_succ r) v]

theorem advance (i j r : Nat) :
    credit (value i j r) (j-r)=value i j (r+1) := by
  unfold credit value
  by_cases h : j≤r
  · rw [Nat.sub_eq_zero_of_le h]
    simp;omega
  have k : (j-r==0)=false := by simp;omega
  rw [k]
  simp;omega

def records (y : Row) (r c : Nat) (b : Bool) :=
  (∀z≤c,count y r z=(z != c)) ∧ marker y r c=b

theorem trace (p : Supports f n B i j) (r : Nat) :
    records (launch f n B j) r (value i j (r+1)) (j-r != 0) := by
  have h := Chain.counts p (k:=r+1) (Nat.le_succ r)
  rw [records,←advance,marked p (Nat.lt_succ_self r)]
  exact ⟨fun z v => (counted p (Nat.lt_succ_self r) z).trans (h.1 z v),h.2⟩

theorem unique {y : Row} {c d : Nat} {b e : Bool}
    (s : records y r c b) (t : records y r d e) : c=d ∧ b=e := by
  have k : c=d := by
    rcases Nat.le_total c d with h|h
    · have g := (s.1 c (by omega)).symm.trans (t.1 c h)
      simpa using g
    have g := (t.1 d (by omega)).symm.trans (s.1 d h)
    exact (show d=c by simpa using g).symm
  subst d
  exact ⟨rfl, s.2.symm.trans t.2⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
