import Rule30.MarchTapReady

namespace Rule30.MovingReel.March.Tap
open Sand (Difference)
open Log (Tape Diff)
open Toggle (Plan Ready skip frame edge)
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 9000
set_option maxHeartbeats 1000000
set_option Elab.async false

variable {x y z : Row} {a b d e : Bool} {u : Duo.Instruction} {i j k n : Nat}
variable {p : Plan} {h g : Tape} {r s : Int}

/-!
Every chosen arm is a causal input to every later second lane
for programs whose gates use only the first operand. Delays, gate
truth tables on that operand and the remaining assignments may vary.
-/
def unary (p : Plan) := ∀k a b d,(p k).op a b=(p k).op a d

theorem unchanged (s : unary p) (a b : Bool) (h : Tape) (k : Nat) :
    (states a b p h k).1=(Toggle.value p a b k).1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [states,Toggle.value]
    dsimp only
    rw [ih,s _ _ _ (Toggle.value p a b k).2]

def flip (h : Tape) (i : Nat) : Tape := fun j=>if j=i then !(h j) else h j

theorem flipped (h : Tape) (i : Nat) : Diff h (flip h i) i :=
  ⟨fun j v=>by simp [flip,show j≠i by omega],by simp [flip]⟩

theorem generated (s : unary p) (a b : Bool) (h : Tape) (k : Nat) :
    ask (drive (Toggle.boot p a b) p h k) (p k) (-1)=raw (Toggle.boot p a b) p k := by
  have e := ready p a b h k
  have u : ask (drive (Toggle.boot p a b) p h k) (p k) (-1)=
      (p k).op (states a b p h k).1 (states a b p h k).2 :=
    Toggle.generated e.inPlace e.data
  rw [u,unchanged s,raw,Toggle.selected,s _ _ _ (Toggle.value p a b k).2]

theorem once (p : Plan) (a b : Bool) (h : Tape) (i k : Nat) :
    (states a b p (flip h i) k).2=
      (if i<k then !(states a b p h k).2 else (states a b p h k).2) := by
  induction k with
  | zero => simp [states]
  | succ k ih =>
    rw [states,states]
    dsimp only
    rw [ih,flip]
    by_cases l : i<k
    · simp [l,show k≠i by omega,show i<k+1 by omega]
    by_cases e : k=i
    · subst k;simp
    simp [l,e,show ¬i<k+1 by omega]

end Rule30.MovingReel.March.Tap
