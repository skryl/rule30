import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchPath

/-! Every deep literal independently switches both a raw
bit and the next physical decision in the chain starting
at the second selector's current readout. The two schedules
agree through that handoff even for unrelated later inputs. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


theorem steer (d : Input) (bs tail₀ tail₁ : List Bool) (m n : Nat) :
    let x := loadedRow d (bs++false::tail₀)
    let y := loadedRow d (bs++true::tail₁)
    let t := launch d m n
    let k := bs.length
    let l := reach x k
    reach y k=l ∧
    (∀i,i≤l+1 → Flow.date y.row 0 (-38) t i=Flow.date x.row 0 (-38) t i) ∧
    (∀i,i<l → Flow.output y.row 0 (-38) t i=Flow.output x.row 0 (-38) t i) ∧
    payload y d m n k=(!payload x d m n k) ∧
    decision y d m n k=(!decision x d m n k) := by
  let x := loadedRow d (bs++false::tail₀)
  let y := loadedRow d (bs++true::tail₁)
  let k := bs.length
  let t := launch d m n
  have f := fresh d
  have v := valid d
  have a := Spine.independent v f bs (false::tail₀)
  have b := Spine.independent v f bs (true::tail₁)
  have s := Spine.markerPin v f bs tail₀ false
  have z := Spine.markerPin v f bs tail₁ true
  have o : y.pos 0 64 (13+k)=x.pos 0 64 (13+k) := b.1.trans a.1.symm
  have g : reach y k=reach x k := congrArg (fun i : Int => ((-38:Int)-i).toNat) o
  have h : Shared (x.pos 0 64 (13+k)+1) y.row x.row := by
    rw [show x.pos 0 64 (13+k)=_ from a.1]
    exact fun i l => (b.2 i l).trans (a.2 i l).symm
  have e : y.row (x.pos 0 64 (13+k))=(!x.row (x.pos 0 64 (13+k))) := by
    rw [show x.pos 0 64 (13+k)=_ from a.1]
    exact z.trans (congrArg (!·) s.symm)
  have w : Flow.site (-38) (reach x k)=x.pos 0 64 (13+k) := ray ..
  rw [←w] at h e
  refine ⟨g,fun i l => Flow.equalDate h 0 t i (by unfold Flow.site;dsimp only [x,k];omega),
    fun i l => Flow.equalOutput h 0 t i (by unfold Flow.site;dsimp only [x,k];omega),?_,?_⟩
  · change Flow.output y.row 0 (-38) t (reach y k)=_
    rw [g]
    exact Flow.flipOutput h e 0 t
  change decide (Flow.pause y.row 0 (-38) t (reach y k+1)=0)=_
  rw [g]
  have u : Flow.Beacon x.row 0 := (installAll d _).valid.high
  have q := Flow.opposite u (by decide : (-38:Int)+1<0) h e t
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro i j l;by_cases y : j=0 <;> simp [y] at l ⊢ <;> simp [l]) _ _ q

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
