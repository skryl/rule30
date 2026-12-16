import Rule30.DoubleRelayBobbinScriptDeckSize

/-! Simultaneous interpretation of the three counters, original script and current tape suffix. A high zero test repairs the right bank regardless of script placement. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Deck
open Track (Kind Controller Ready kind count sweep)
open Weave.Counter (Move Path Safe)
set_option Elab.async false

open Track.Script (encode padded)
variable {Q : Type} {bs : List Bool} {n : Nat} {side : Bool} {s : Config Q} {u v : Bank}

structure Fit (bs : List Bool) (s : Config Q) (n : Nat) (side : Bool) (u : Bank) : Prop where
  counts : ∀d,marks (some d) u=2^value d s
  bits : Tape side u (encode bs) (padded n s.tape)

def Holds (bs : List Bool) (s : Config Q) (w : List (Cell Q)) :=
  ∃n u v, Fit bs s n false u ∧ Fit bs s n true v ∧ w=load s.pc u v

theorem Fit.same (a : Fit bs s n false u) (b : Fit bs s n true v) (d : Option Axis) :
    marks d u=marks d v := by
  cases d with
  | none => rw [a.bits.marks,b.bits.marks]
  | some d => rw [a.counts,b.counts]

theorem Fit.test (a : Fit bs s n side u) (d : Axis) :
    odd (marks (some d) u)=decide (value d s=0) := by
  rw [a.counts]
  exact Track.Twin.parityPower _

theorem Fit.bit (a : Fit bs s n side u) :
    odd (marks none u)=s.tape.headD false := a.bits.one n s.tape rfl

theorem change_value (s : Config Q) (x d : Axis) (r : Q) (k : Nat) :
    value x (set d s r k) = if x=d then k else value x s := by
  cases d <;> cases x <;> rfl

theorem Fit.inc (a : Fit bs s n side u) (d : Axis) (r : Q) :
    Fit bs (set d s r (value d s+1)) n side (rewrite (.inc d r) u) := by
  refine ⟨fun x => ?_,?_⟩
  · rw [marks_inc,a.counts,change_value]
    split
    · subst x;rw [Nat.pow_succ,Nat.mul_comm]
    rfl
  cases d <;> exact a.bits.inc _ _

theorem Fit.rewind (a : Fit bs s n side u) (r : Q) :
    Fit bs {s with pc:=r,tape:=bs} 0 side (rewrite (.rewind r) u) := by
  refine ⟨fun x => ?_,a.bits.rewind _⟩
  rw [marks_rewind,a.counts]
  cases x <;> rfl

theorem Fit.read (a : Fit bs s n side u) (r : Q) :
    let b := s.tape.headD false
    Fit bs {s with pc:=r,tape:=s.tape.tail} (consumed n s.tape) side
      ((scan none (side && b) u).map (adjust none b)) := by
  dsimp only
  refine ⟨fun x => ?_,a.bits.pop⟩
  rw [marks_read,a.counts]
  cases x <;> rfl

def down (s : Config Q) (d : Axis) (q r : Q) :=
  if value d s=0 then {s with pc:=r} else set d s q (value d s-1)

theorem down_value (s : Config Q) (x d : Axis) (q r : Q) :
    value x (down s d q r)=if x=d then value x s-1 else value x s := by
  rw [down]
  split
  · have eq : value x ({s with pc:=r})=value x s := by cases x <;> rfl
    rw [eq]
    split
    · subst x;omega
    rfl
  rw [change_value]
  split
  · subst x;rfl
  rfl

theorem down_tape (s : Config Q) (d : Axis) (q r : Q) :
    (down s d q r).tape=s.tape := by
  rw [down];split
  · rfl
  cases d <;> rfl

theorem down_pc (s : Config Q) (d : Axis) (q r : Q) :
    (down s d q r).pc=if decide (value d s=0) then r else q := by
  simp only [down,decide_eq_true_eq];split
  · rfl
  cases d <;> rfl

theorem Fit.left (a : Fit bs s n false u) (d : Axis) (q r : Q) :
    Fit bs (down s d q r) n false (scan (some d) false u) := by
  refine ⟨fun x => ?_,?_⟩
  · rw [marks_dec,a.counts,down_value]
    split
    · exact Track.Twin.firstPower _
    rfl
  rw [down_tape]
  exact a.bits.dec _ _

theorem Fit.right (a : Fit bs s n true u) (d : Axis) (q r : Q) :
    let b := decide (value d s=0)
    Fit bs (down s d q r) n true (repair (some d) b ++ scan (some d) b u) := by
  dsimp only
  refine ⟨fun x => ?_,?_⟩
  · rw [marks_repair,marks_dec,a.counts,down_value]
    by_cases e : x=d
    · subst x;simpa using Track.Twin.secondPower (value d s)
    simp [e]
  rw [down_tape]
  cases decide (value d s=0)
  · exact a.bits.dec _ _
  exact .reg _ (a.bits.dec _ _)

end Rule30.DoubleRelay.Bobbin.Script.Deck
