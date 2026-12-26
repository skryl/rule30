import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchLong

/-! Launch a chain at the current downstream readout.
At any phase, observe every sixty-fourth launch. Its
actual CNOT and immediate-versus-delayed choices have
the full rank laws starting at the first extra operand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


def launch (d : Input) (m n : Nat) := 8192*(m+64*n)+readAt d.a

def reach (r : Spine.Frame) (k : Nat) := index (-38) (r.list 0 64 (13+k))

def payload (r : Spine.Frame) (d : Input) (m n k : Nat) :=
  Flow.output r.row 0 (-38) (launch d m n) (reach r k)

def decision (r : Spine.Frame) (d : Input) (m n k : Nat) :=
  decide (Flow.pause r.row 0 (-38) (launch d m n) (reach r k+1)=0)

theorem ray (d : Input) (bs : List Bool) (k : Nat) :
    let r := loadedRow d bs
    Flow.site (-38) (reach r k)=r.pos 0 64 (13+k) := by
  have h : Holds (loadedRow d bs).row false false d.a true false := trim (unchanged d bs)
  have y := outside (installAll d bs).valid h (6+k)
  rw [show 7+(6+k)=13+k by omega] at y
  dsimp only
  unfold reach Flow.site index Spine.Frame.pos at *
  omega

theorem timed (d : Input) (m n k : Nat) :
    launch d m (n+2^k)=pulse 64 (13+k)+launch d m n := by
  rw [launch,launch,pulse,Nat.pow_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  simp only [←Nat.mul_assoc]
  omega

theorem vary (d : Input) (bs : List Bool) (m n k : Nat) :
    let r := loadedRow d bs
    payload r d m (n+2^k) k=(!payload r d m n k) ∧
      decision r d m (n+2^k) k=(!decision r d m n k) := by
  let r := loadedRow d bs
  have v := (installAll d bs).valid
  have z : Spine.Mark r.row (pulse 64 (13+k)) (r.pos 0 64 (13+k)) := v.field.mark _
  have y : Flow.site (-38) (reach r k)=r.pos 0 64 (13+k) := ray d bs k
  rw [←y] at z
  constructor
  · rw [payload,timed,Ruler.output]
    exact Flow.flipOutput z.same z.diff _ _
  rw [decision,decision,timed,Ruler.pause]
  have h := Flow.opposite v.high (by decide : (-38:Int)+1<↑(0:Nat))
    z.same z.diff (launch d m n)
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro i j l;by_cases y : j=0 <;> simp [y] at l ⊢ <;> simp [l]) _ _ h

theorem stream (d : Input) (bs : List Bool) (m : Nat) :
    let r := loadedRow d bs
    Counter (payload r d m) ∧ Counter (decision r d m) ∧
    ∀n,let u := m+64*n
      let t := 8192*u
      Chain r.row 0 (-38) (launch d m n) ∧
      Flow.output r.row 0 (-38) (launch d m n) 0=
        (cell r.row t (-38) ^^ decoder d.a (route r.row u) (registers r.row u).z
          (cell r.row t (-36)) (cell r.row t (-37))) := by
  refine ⟨counter (fun n k => (vary d bs m n k).1),
    counter (fun n k => (vary d bs m n k).2),?_⟩
  intro n
  have z := repeating d bs (m+64*n)
  refine ⟨z.2.2,?_⟩
  rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero,←same]
  exact z.2.1.read

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
