import Rule30.TransitSpoolInit
import Rule30.WatchHeadBoundary
import Rule30.WatchHeadPilot

/-!
A clear interval sends the freshly computed target out to a remote
gate. For even propagation delays both independent gate operands can
be literal. No neighboring bit beyond the target is prescribed.
-/
namespace Rule30.Transit.Spool

open Ruler (frame)
def wire (d : Nat) : Int := -2-2*↑d
def operand (d : Nat) := wire d-1
def target (d : Nat) := wire d-2
def Clear (x : Row) (d : Nat) := ∀ j, wire d≤j → j< -2 → x j=false

variable {x : Row} {d t : Nat}

theorem carried (h : Clear x d) (l : 0<d) :
    frame x d (wire d)=x (-2) := by
  rw [frame,HeadBoundary.clear l (fun j a u =>
    h j (by omega) (by unfold wire at *;omega)),h _ (Int.le_refl _) (by unfold wire;omega),
    show wire d+2*↑d= -2 by unfold wire;omega,Bool.false_xor]

theorem unchanged (h : Clear x d) (l : t≤d) :
    frame x t (operand d)=x (operand d) := by
  by_cases z : t=0
  · rw [z,Ruler.origin]
  rw [frame,HeadBoundary.clear (by omega) (fun j a u =>
    h j (by unfold operand at a;omega) (by unfold operand wire at *;omega)),
    h (operand d+2*↑t) (by unfold operand;omega) (by unfold operand wire;omega),Bool.xor_false]

theorem early (h : Clear x d) (l : t<d) :
    frame x t (wire d)=false := by
  by_cases z : t=0
  · rw [z,Ruler.origin,h _ (Int.le_refl _) (by unfold wire;omega)]
  rw [frame,HeadBoundary.clear (by omega) (fun j a u =>
    h j (by omega) (by unfold wire at *;omega)),h _ (Int.le_refl _) (by unfold wire;omega),
    h _ (by omega) (by unfold wire;omega)]
  rfl

theorem idle (h : Clear x d) (l : t≤d) :
    frame x t (target d)=(x (target d) ^^ (decide (t%2=1) && x (operand d))) := by
  induction t with
  | zero => simp [Ruler.origin]
  | succ t ih =>
    rw [HeadPilot.tick,show target d+1=operand d by unfold operand target;omega,
      show target d+2=wire d by unfold target;omega,unchanged h (by omega),early h l,
      ih (by omega),localRule,Bool.or_false]
    by_cases e : t%2=1
    · simp [e,show ¬(t+1)%2=1 by omega,Bool.xor_assoc]
    simp [e,show (t+1)%2=1 by omega]

theorem gate (h : Clear x d) (l : 0<d) (e : d%2=0) :
    frame x d (wire d)=x (-2) ∧ frame x d (operand d)=x (operand d) ∧
    frame x d (target d)=x (target d) ∧
    frame x (d+1) (target d)=(x (target d) ^^ (x (operand d) || x (-2))) := by
  have i : frame x d (target d)=x (target d) := by
    rw [idle h (Nat.le_refl _),e]; simp
  refine ⟨carried h l,unchanged h (Nat.le_refl _),i,?_⟩
  rw [HeadPilot.tick,show target d+1=operand d by unfold operand target;omega,
    show target d+2=wire d by unfold target;omega,unchanged h (Nat.le_refl _),
    carried h l,i]
  rfl

end Rule30.Transit.Spool
