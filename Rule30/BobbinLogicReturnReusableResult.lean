import Rule30.BobbinLogicReturnReusableProgram

/-! The compiled plans meet the same whole-queue acceptance condition
as a proposed general CM2 controller. Back edges are restricted to the
zero exit of a guard. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
open Sample (Frame)
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

theorem valid : Sample.Valid table machine := by
  intro q
  have h : (table.frame q).present=true := supplied _
  cases q with
  | halt =>
    rw [machine,Sample.ok,Sample.fast]
    intro x y
    rw [Sample.blank_eq]
    exact Stack.exit ⟨0,[]⟩ (Stack.count x) (Stack.count y)
  | incX r =>
    rw [machine,Sample.ok,h,Bool.true_and,Sample.fast]
    intro x y
    rw [Frame.moreX_eq]
    exact incX r x y
  | incY r =>
    rw [machine,Sample.ok,h,Bool.true_and,Sample.fast]
    intro x y
    rw [Frame.moreY_eq]
    exact incY r x y
  | decX n z =>
    rw [machine,Sample.ok,h,Bool.true_and,Bool.and_eq_true,Sample.fast,Sample.fast]
    constructor
    · intro x y
      rw [Frame.zeroX_eq,Frame.zeroX_eq]
      exact decX n z 0 y
    intro x y
    rw [Frame.moreX_eq]
    exact decX n z (x+1) y
  | decY n z =>
    rw [machine,Sample.ok,h,Bool.true_and,Bool.and_eq_true,Sample.fast,Sample.fast]
    constructor
    · intro x y
      rw [Frame.zeroY_eq,Frame.zeroY_eq]
      exact decY n z x 0
    intro x y
    rw [Frame.moreY_eq]
    exact decY n z x (y+1)
  | guardX n =>
    rw [machine,Sample.ok,h,Bool.true_and,Bool.and_eq_true,Sample.fast,Sample.fast]
    constructor
    · intro x y
      rw [Frame.zeroX_eq]
      exact left_zero (build n) y 1
    intro x y
    rw [Frame.moreX_eq]
    exact left_positive (build n) x y
  | guardY n =>
    rw [machine,Sample.ok,h,Bool.true_and,Bool.and_eq_true,Sample.fast,Sample.fast]
    constructor
    · intro x y
      rw [Frame.zeroY_eq]
      exact right_zero (build n) x 1
    intro x y
    rw [Frame.moreY_eq]
    exact right_positive (build n) x y

def literal (q : Plan) (x y : Nat) := Sample.install table ⟨q,x,y⟩

theorem program (q : Plan) (x y : Nat) :
    (∃i,line source (literal q x y) i=[]) ↔
    Halts (Two.step machine) (Two.stopped machine) ⟨q,x,y⟩ :=
  Sample.source_iff valid _

/-- A test which uses the zero branch of an ordinary decrement
to select a different order of subsequent guard instructions. -/
def choose : Plan := .decX (.guardY (.guardX .halt)) (.incX (.guardX .halt))

theorem example_iff (x y : Nat) :
    (∃i,line source (literal choose x y) i=[]) ↔ x=0 ∨ (y≠0 ∧ x≥2) := by
  rw [Fifo.halt,literal,Sample.install,Energy.install]
  change drains (state choose x y) ↔ _
  have done (m n : Nat) : drains (state .halt m n) :=
    ⟨50,congrArg State.ones (Stack.exit ⟨0,[]⟩ (Stack.count m) (Stack.count n))⟩
  rw [choose,Depth.drop _ 65,decX]
  cases x with
  | zero =>
    rw [if_pos rfl,Depth.drop _ 65,incX]
    change drains ((left (build .halt)).load 1 y) ↔ _
    rw [left_halts]
    exact iff_of_true ⟨by decide,done 0 y⟩ (.inl rfl)
  | succ x =>
    rw [if_neg (Nat.succ_ne_zero _)]
    change drains ((right (left (build .halt))).load x y) ↔ _
    rw [right_halts,left_halts]
    exact ⟨fun h => .inr ⟨h.1,by have := h.2.1;omega⟩,
      fun h => ⟨by omega,by omega,done _ _⟩⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Reusable
