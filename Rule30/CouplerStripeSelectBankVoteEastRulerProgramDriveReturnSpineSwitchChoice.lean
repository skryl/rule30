import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchExtend

/-! Changing one deep literal reverses its physical output
and the next branch at every launch. Even arbitrary changes
to the later operands preserve these contrasts and all
earlier handoffs. No timing-dependent input is required. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


structure Contrast (x y : Spine.Frame) (k : Nat) : Prop where
  slotEq : slot y k=slot x k
  marker : y.pos 0 64 (21+k)=x.pos 0 64 (21+k)
  before : ∀t j,j≤slot x k+1 →
    Flow.date y.row 0 (-33) t j=Flow.date x.row 0 (-33) t j
  earlier : ∀t j,j<slot x k →
    Flow.output y.row 0 (-33) t j=Flow.output x.row 0 (-33) t j
  value : ∀t,Flow.output y.row 0 (-33) t (slot y k)=
    (!Flow.output x.row 0 (-33) t (slot x k))
  choice : ∀t,Flow.pause y.row 0 (-33) t (slot y k+1)=0 ↔
    Flow.pause x.row 0 (-33) t (slot x k+1)≠0

variable {r x y : Spine.Frame} {k : Nat}

theorem Contrast.changed (h : Contrast x y k) (n : Nat) :
    sample y n k=(!sample x n k) ∧ flag y n k=(!flag x n k) := by
  refine ⟨h.value _,?_⟩
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro i j l;by_cases u : j=0 <;> simp [u] at l ⊢ <;> simp [l]) _ _ (h.choice _)

theorem contrast (v : Spine.Valid x 0 64)
    (m : y.pos 0 64 (21+k)=x.pos 0 64 (21+k))
    (h : Shared (x.pos 0 64 (21+k)+1) y.row x.row)
    (e : y.row (x.pos 0 64 (21+k))=(!x.row (x.pos 0 64 (21+k)))) :
    Contrast x y k := by
  have s : slot y k=slot x k := congrArg (fun i : Int => ((-33:Int)-i).toNat) m
  rw [←whereAt v] at h e
  refine ⟨s,m,fun t j l => Flow.equalDate h 0 t j (by unfold Flow.site;omega),
    fun t j l => Flow.equalOutput h 0 t j (by unfold Flow.site;omega),?_,?_⟩
  · rw [s]
    exact Flow.flipOutput h e _
  rw [s]
  exact Flow.opposite v.high (by decide) h e

theorem controls (v : Spine.Valid r 0 64)
    (f : Spine.Fresh r 0 64 21) (bs tail₀ tail₁ : List Bool) :
    let x := Spine.load r 0 64 21 (bs++false::tail₀)
    let y := Spine.load r 0 64 21 (bs++true::tail₁)
    Contrast x y bs.length := by
  have a := Spine.independent v f bs (false::tail₀)
  have b := Spine.independent v f bs (true::tail₁)
  have s := Spine.markerPin v f bs tail₀ false
  have t := Spine.markerPin v f bs tail₁ true
  dsimp only at a b s t ⊢
  apply contrast (Spine.compile v f _).valid (b.1.trans a.1.symm)
  · rw [a.1]
    exact fun i l => (b.2 i l).trans (a.2 i l).symm
  rw [a.1,t,s]
  rfl

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
