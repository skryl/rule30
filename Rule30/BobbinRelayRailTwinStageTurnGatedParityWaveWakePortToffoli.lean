import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortSystem

/-!
Eight separate encoded inputs at a common date, with the third argument supplied by a debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def rear (b : Bool) : Nat := if b then 0 else 1

theorem supplied (b : Bool) : pulse 1 (rear b)=b := by cases b <;> decide

theorem cost (b : Bool) : Rear.cost (rear b)≤1 := by cases b <;> decide

theorem fits (b : Bool) {N : Nat} (u : 1≤N) : rear b≤N := by
  cases b <;> simp [rear,u]

def Family (x : Row) (o : Int) (T n N r i j : Nat) :=
  ∃w p q g,∀a b d c : Bool,
    let v := pins w i j (a ^^ p) (b ^^ q)
    let y := layout x o T n N r v 1 (rear (g ^^ d)) c
    let t := date N r
    let z := origin N
    Installed y x o T n N r v 1 (rear (g ^^ d)) ∧
    read y z t t i=(a ^^ p) ∧ read y z t t j=(b ^^ q) ∧
    read y z t t n=(g ^^ d) ∧ read y z t (t+1) n=((a && b) ^^ d)

variable {x : Row} {o : Int} {T n N r i j : Nat}

theorem family (h : Drifted x o T) (u : 1≤N) (l : i<n) (m : j<n)
    (e : i≠j) (f : Program x o T n N r i j) : Family x o T n N r i j := by
  obtain ⟨w,p,q,g,k⟩ := f
  refine ⟨w,p,q,g,?_⟩
  intro a b d c v y t z
  have s := installed h u (fits (g ^^ d) u) (cost _) n r v c
  have o' := operatesOn h u (fits (g ^^ d) u) (cost _) n r v c
  refine ⟨s,?_,?_,o'.2.1.trans (supplied _),o'.2.2.2.trans ?_⟩
  · exact (o'.1 i l).trans (if_pos rfl)
  · exact (o'.1 j m).trans ((if_neg (Ne.symm e)).trans (if_pos rfl))
  unfold v
  rw [k,supplied]
  cases g <;> cases a <;> cases b <;> cases d <;> rfl

theorem toffoli (h : Drifted x o T) (u : 1≤N) (n : Nat) :
    ∃r<4,∀i<n,∀j<n,i≠j → Family x o T n N r i j := by
  obtain ⟨r,k,w⟩ := shared h n N
  exact ⟨r,k,fun _ l _ m e => family h u l m e (w _ l _ m e)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port
