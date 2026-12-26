import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchProbe

/-! Extend the selector and stored result by an arbitrary
number of independent literal operands on the same chain.
Their positions are computed on the preceding partial input. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Extended (r : Spine.Frame) (p q a b e g z : Bool) : Prop where
  initial : Suffix r.row 0 (-35) (bits p q a b e ⟨g,z⟩)
  blocks : ∀n,Block r.row n p q a b e
  selected : ∀n,r.pos 0 64 5=chosen r.row (8192*n)
  stream : Probe r p q a b e

variable {r : Spine.Frame} {p q a b e g z : Bool}

theorem edgeBound {m : Int} (h : Spine.Valid ⟨panel p q a b e g z,m⟩ 0 64) :
    -35≤m := by
  apply Int.le_of_not_gt
  intro y
  have u : panel p q a b e g z m=true := h.left.1
  rw [(limits ..).1 _ (by omega)] at u
  contradiction

theorem preserve (v : Spine.Valid r 0 64)
    (f : Spine.Fresh r 0 64 21) (s : Suffix r.row 0 (-35) (bits p q a b e ⟨g,z⟩))
    (bs : List Bool) :
    let y := Spine.load r 0 64 21 bs
    Spine.Image r y 0 64 21 bs ∧ Extended y p q a b e g z := by
  let y := Spine.load r 0 64 21 bs
  have t := Spine.compile v f bs
  have a₁ := v.deep 21
  have h : Suffix y.row 0 (-35) (bits p q a b e ⟨g,z⟩) := by
    intro i
    rw [start,t.untouched _ (by omega),←start r.row,s]
  have u : Holds y.row p q a b e := trim h
  exact ⟨t,h,block h,fun n => (rank u t.valid.field n).2.2,probes t.valid u⟩

theorem expanded (p q a b e g z : Bool) :
    let x := panel p q a b e g z
    ∃m,let r : Spine.Frame := ⟨x,m⟩
      Spine.Valid r 0 64 ∧ Spine.Fresh r 0 64 21 ∧
      ∀bs : List Bool,let y := Spine.load r 0 64 21 bs
        Spine.Image r y 0 64 21 bs ∧ Extended y p q a b e g z := by
  obtain ⟨m,v,_,_,_⟩ := row p q a b e g z
  have u : -35≤m := edgeBound v
  have l := v.deep 21
  have f : Spine.Fresh ⟨panel p q a b e g z,m⟩ 0 64 21 := by
    unfold Spine.Fresh
    change _ < m
    omega
  exact ⟨m,v,f,preserve v f (Drive.load _ _ _)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
