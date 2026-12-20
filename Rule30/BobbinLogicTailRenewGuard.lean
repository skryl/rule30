import Rule30.BobbinLogicTailRenewGraph
import Rule30.BobbinLogicReturnPressureShort

/-! Nonempty pending storage needs a neutral history on the second
population. The two standard data histories both fail this condition
when the normalized middle controller has no highs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew.Graph
open Ages.Fold (root image SendsTo translate)
open Base25.Switch (wait)
set_option Elab.async false
set_option maxRecDepth 10000

def shortArm (b : Bool) : Lane :=
  ⟨if b then 0 else 4,((Pressure.Short.active (some b)).take (if b then 30 else 38)).tail,
    Pressure.Short.finish (some b)⟩

theorem pairs (q : Nat) : wait q=Pressure.Short.delay q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [wait,Action.rep,←wait,ih,Pressure.Short.delay,Pressure.Short.delay,Nat.mul_succ]
    rfl

theorem shortPath (b : Bool) (q : Nat) :
    history (shortArm b) ((if b then 2 else 0)+q)=Pressure.Short.output (some b) q := by
  rw [history,wait,Action.rep.add,←show wait q=Action.rep [0,0] q from rfl,pairs]
  cases b <;> rfl

/-- The root of the middle word fixes the first passive phase.
Its normalized image fixes every subsequent passive phase. -/
def passive (p : Lane) (r : Digit) (w : Tape) :=
  (p.first+r)::Action.act (Normal.move p.first w) p.pre

def neutral (p : Lane) (r : Digit) (w : Tape) :=
  Action.act [2] (passive p r w)=passive p r w

theorem passiveGuard {p : Lane} {q : Nat} {m s v : Tape}
    (h : SendsTo (history p q) m s v) (k : Action.act [2] s=s) :
    neutral p (root m) (image m) := by
  have i : ∃z,s=passive p (root m) (image m)++z := by
    rw [←h.1,history,Action.act,translate,List.append_assoc,Action.extend]
    exact ⟨_,rfl⟩
  obtain ⟨z,rfl⟩ := i
  rw [Action.extend] at k
  have g := congrArg (List.take (passive p (root m) (image m)).length) k
  rw [List.take_left,←Action.length [2] (passive p (root m) (image m)),List.take_left] at g
  exact g

private theorem conflict (p : Lane) (P : p=arm false ∨ p=arm true ∨
    p=shortArm false ∨ p=shortArm true) (r : Digit) : ¬neutral p r [] := by
  rcases P with rfl|rfl|rfl|rfl <;> unfold neutral passive <;> decide +revert +kernel

theorem positive {p : Lane} {q : Nat} {m s v : Tape}
    (P : p=arm false ∨ p=arm true ∨ p=shortArm false ∨ p=shortArm true)
    (h : SendsTo (history p q) m s v) (k : Action.act [2] s=s) :
    0<(image m).length := by
  apply List.length_pos_iff.mpr
  intro f
  have g := passiveGuard h k
  rw [f] at g
  exact conflict p P _ g

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Renew.Graph
