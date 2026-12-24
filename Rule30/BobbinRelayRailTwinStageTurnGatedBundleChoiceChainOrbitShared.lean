import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainOrbitDecode

/-! A finite patch between a single fixed periodic west and a blank east. Every input uses the same infinitely many single-cell debit dates and sites. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000

def encode (i j : Nat) : Row :=
  launch (Reread.exactTape (max i j) i j) (Reread.sizeAt (max i j) i j)
    (Reread.bias (max i j)) j

theorem uniform (i j : Nat) :
    let y := encode i j
    (∀x≤407-21796*(j:Int), y x=background x) ∧
    (∀x>(Reread.budget (max i j):Int), y x=false) ∧
    (∀r a d, decoded y r a d ↔ a=i+(r-j) ∧ d=j-r) ∧
    (∀r a d, decoded y r a d → decoded y (r+1) (credit a d) (d-1)) ∧
    (∀r, min j (r+1)≤i → guard y r=(i-min j (r+1)==0)) ∧
    (∀r, firstLow y r ↔ r=i ∧ i<j) ∧
    ((∃r, Rule30.run y (780+14865*r) (68-6931*↑r)=false) ↔ i<j) := by
  have u := Nat.le_max_left i j
  have v := Nat.le_max_right i j
  have p := square u v
  refine ⟨west _ _ _ _,?_,fun r _ _ => recover p r,fun _ _ _ => step p,
    fun r => balance p,refusal p,rejected p⟩
  intro z h
  have g := (Reread.sized u v).1
  apply blank
  omega

def exampleRow (b : Bool) :=
  launch (Reread.tape false b 1 0 31) (Reread.depthAt 1 0) 786 (if b then 2 else 1)

theorem examples (b : Bool) :
    let y := exampleRow b
    Rule30.run y 780 68=true ∧ Rule30.run y 796 83=true ∧
    (Rule30.run y 15645 (-6863)=false ↔ b=true) ∧
    (∀r, firstLow y r ↔ r=1 ∧ b=true) ∧
    (∀m, decoded y ((if b then 2 else 1)+m) (1+m) 0) := by
  have p := compact b
  have h := balance p (r:=0) (by cases b <;> decide)
  have a : debit (exampleRow b) 0=true :=
    Bool.ne_false_iff.mp fun e => (by decide : (0:Nat)≠1)
      (((refusal p 0).mp ⟨by intro k t;omega,e⟩).1)
  have l : ∀r, firstLow (exampleRow b) r ↔ r=1 ∧ b=true :=
    fun r => (refusal p r).trans (and_congr Iff.rfl (by cases b <;> decide))
  have z : ∀r<1,debit (exampleRow b) r=true := by
    intro r v
    rw [show r=0 by omega,a]
  refine ⟨a,?_,?_,l,grows p⟩
  · cases b <;> exact h
  exact (and_iff_right z).symm.trans ((l 1).trans (and_iff_right rfl))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Orbit
