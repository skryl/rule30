import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChain

/-!
A finite initial patch with permanent independence to the east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- The four original rows before auxiliary bits are supplied. -/
abbrev Seeds := Bool → Bool → Row

/-- Eastgoing intercept of the j-th result. -/
def line (H : Int) (j : Nat) := H-2*↑j

def toggle (x : Row) (a : Int) (b : Bool) := if b then Wire.flipAt x a else x

/-- Load two new cells to the west for each operation. z supplies the
middle cell and p supplies an independent adjustment on the target. -/
def edit (x : Row) (H : Int) (z p : Tape) : Nat → Row
  | 0 => x
  | j+1 => toggle (toggle (edit x H z p j) (line H j-1) (z j))
      (line H (j+1)) (p j)

theorem invert (x : Row) (a : Int) (b : Bool) (t : Nat) :
    Rule30.run (toggle x a b) t (↑t+a)=(Rule30.run x t (↑t+a) ^^ b) ∧
    ∀q : Int,↑t+a<q → Rule30.run (toggle x a b) t q=Rule30.run x t q := by
  cases b
  · exact ⟨(Bool.xor_false _).symm,fun _ _ => rfl⟩
  simpa only [toggle,if_true,Bool.xor_true] using Wire.Bus.ray x a t

theorem outside (x : Row) (a : Int) (b : Bool) {q : Int} (l : q≠a) :
    toggle x a b q=x q := by
  cases b <;> simp [toggle,Wire.flipAt,l]

theorem finite (x : Row) (H : Int) (z p : Tape) (j : Nat) (q : Int)
    (l : q<line H j ∨ H≤q) : edit x H z p j q=x q := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold line at *
    rw [edit,outside _ _ _ (by unfold line;omega),outside _ _ _ (by unfold line;omega)]
    exact ih (by omega)

variable {j k : Nat} {z p z' p' : Tape}

theorem samePrefix (x : Row) (H : Int) (a : ∀i<j,z i=z' i) (b : ∀i<j,p i=p' i) :
    edit x H z p j=edit x H z' p' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [edit,edit,a j (by omega),b j (by omega),ih (fun i d => a i (by omega))
      (fun i d => b i (by omega))]

theorem fresh (x : Row) (H : Int) (z p : Tape) (j : Nat) (a b : Bool) :
    edit x H (setBit z j a) (setBit p j b) (j+1)=
      toggle (toggle (edit x H z p j) (line H j-1) a) (line H (j+1)) b := by
  rw [edit,samePrefix (j:=j) (z:=setBit z j a) (p:=setBit p j b) (z':=z) (p':=p) x H
    (fun i d => by simp only [setBit,if_neg (show i≠j by omega)])
    (fun i d => by simp only [setBit,if_neg (show i≠j by omega)])]
  simp only [setBit,if_true]

theorem stable (x : Row) (H : Int) (z p : Tape) (l : j≤k) (t : Nat) (q : Int)
    (a : ↑t+line H j≤q) :
    Rule30.run (edit x H z p k) t q=Rule30.run (edit x H z p j) t q := by
  induction l with
  | refl => rfl
  | @step k l ih =>
    have h : j≤k := l
    unfold line at a
    rw [edit,(invert _ _ _ _).2 q (by unfold line;omega),
      (invert _ _ _ _).2 q (by unfold line;omega),ih]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain
