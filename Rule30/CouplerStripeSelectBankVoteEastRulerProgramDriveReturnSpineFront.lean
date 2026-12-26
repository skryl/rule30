import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpine

/-! A moving target west of a blank gap first receives the
eastern source after half the distance rounded up. At even
distances it receives the source alone. At odd distances
the source is combined with its eastern neighbor by OR. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def air (x : Row) (t : Nat) (o r : Int) :=
  ∀i : Int,r<i → i<o → right x t i=false

def wait (o r : Int) := (o-r+1).toNat/2

def mask (x : Row) (t : Nat) (o r : Int) :=
  right x t o || (decide (r+2*↑(wait o r)=o+1) && right x t (o+1))

variable {x : Row} {t n : Nat} {o r i : Int}

theorem early (h : air x t o r) (w : r≤i) (l : i+2*↑n<o) :
    right x (t+n) i=right x t i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,Switch.Register.advance,ih w (by omega),
      ih (i:=i+1) (by omega) (by omega),ih (i:=i+2) (by omega) (by omega),
      h (i+1) (by omega) (by omega),h (i+2) (by omega) (by omega),Bool.or_false,
      Bool.xor_false]

theorem front (h : air x t o r) (w : r<i) (l : i+2*↑n=o) :
    right x (t+n) i=right x t o := by
  induction n generalizing i with
  | zero => rw [Nat.add_zero,show i=o by omega]
  | succ n ih =>
    rw [←Nat.add_assoc,Switch.Register.advance,early h (by omega) (by omega),
      early h (i:=i+1) (by omega) (by omega),ih (i:=i+2) (by omega) (by omega),
      h i w (by omega),h (i+1) (by omega) (by omega),Bool.false_or,Bool.false_xor]

theorem secondFront (h : air x t o r) (w : r<i) (l : i+2*↑(n+1:Nat)=o+1) :
    right x (t+(n+1)) i=(right x t o || right x t (o+1)) := by
  rw [←Nat.add_assoc,Switch.Register.advance,early h (by omega) (by omega),
    front h (i:=i+1) (by omega) (by omega),h i w (by omega),Bool.false_xor]
  induction n generalizing i with
  | zero => rw [Nat.add_zero,show i+2=o+1 by omega]
  | succ n ih =>
    rw [←Nat.add_assoc,Switch.Register.advance,early h (i:=i+2) (by omega) (by omega),
      front h (i:=i+2+1) (by omega) (by omega),h (i+2) (by omega) (by omega),
      Bool.false_xor,←Bool.or_assoc,Bool.or_self]
    exact ih (i:=i+2) (by omega) (by omega)

theorem arrival (h : air x t o r) (l : r<o) :
    right x (t+wait o r) r=(right x t r ^^ mask x t o r) := by
  obtain ⟨n,e⟩ : ∃n,wait o r=n+1 := ⟨wait o r-1,by unfold wait;omega⟩
  have u : r+2*↑(n+1:Nat)=o ∨ r+2*↑(n+1:Nat)=o+1 := by unfold wait at e;omega
  rw [mask,e,←Nat.add_assoc,Switch.Register.advance,early h (by omega) (by omega)]
  rcases u with u|u
  · rw [early h (i:=r+1) (by omega) (by omega),
      front h (i:=r+2) (by omega) (by omega),h (r+1) (by omega) (by omega),
      decide_eq_false (by omega),Bool.false_and,Bool.or_false,Bool.false_or]
  rw [front h (i:=r+1) (by omega) (by omega),decide_eq_true u,Bool.true_and]
  cases n with
  | zero => rw [Nat.add_zero,show r+2=o+1 by omega]
  | succ n =>
    rw [secondFront h (i:=r+2) (by omega) (by omega),←Bool.or_assoc,Bool.or_self]

theorem quietArrival (h : air x t o r) (l : r<o) (q : right x t (o+1)=false) :
    right x (t+wait o r) r=(right x t r ^^ right x t o) := by
  rw [arrival h l,mask,q,Bool.and_false,Bool.or_false]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Spine
