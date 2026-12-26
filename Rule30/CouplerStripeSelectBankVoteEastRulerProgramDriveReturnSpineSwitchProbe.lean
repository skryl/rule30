import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineSwitchPanel
import Rule30.CouplerStripeSelectBankVoteEastRulerProgramDriveReturnSpineProgram

/-! Start the unbounded chain with the raw selected result
at ray minus 33. Sample the launches after every 2^14 board
cycles. Starting at rank 21 all later markers are strictly
inside this transfer path, with the full counter law. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
open Switch.Register (right Shared Cycle)
attribute [local irreducible] cell Switch.Register.right


open Spine (Valid)

def tick (n : Nat) := 8192*(16384*n)+2240
def slot (r : Spine.Frame) (k : Nat) := index (-33) (r.list 0 64 (21+k))

def sample (r : Spine.Frame) (n k : Nat) :=
  Flow.output r.row 0 (-33) (tick n) (slot r k)

def flag (r : Spine.Frame) (n k : Nat) :=
  decide (Flow.pause r.row 0 (-33) (tick n) (slot r k+1)=0)

structure Probe (r : Spine.Frame) (p q a b e : Bool) : Prop where
  chain : ∀n,Chain r.row 0 (-33) (tick n)
  source : ∀n,Flow.output r.row 0 (-33) (tick n) 0=answer r.row (8192*(16384*n))
  value : ∀n,Flow.output r.row 0 (-33) (tick n) 0=(e ^^ select (command p q) a b)
  sites : ∀k,Flow.site (-33) (slot r k)=r.pos 0 64 (21+k)
  data : Counter (sample r)
  choices : Counter (flag r)

variable {r : Spine.Frame} {p q a b e : Bool}

theorem whereAt (v : Valid r 0 64) (k : Nat) :
    Flow.site (-33) (slot r k)=r.pos 0 64 (21+k) := by
  have z := v.deep (21+k)
  unfold slot Flow.site index Spine.Frame.pos at *
  omega

theorem phase (n k : Nat) :
    tick (n+2^k)=pulse 64 (21+k)+tick n := by
  rw [tick,tick,pulse,Nat.pow_add,Nat.mul_add,Nat.mul_add]
  simp only [←Nat.mul_assoc]
  omega

theorem variation (v : Valid r 0 64) (n k : Nat) :
    sample r (n+2^k) k=(!sample r n k) ∧ flag r (n+2^k) k=(!flag r n k) := by
  have w := whereAt v k
  have z : Spine.Mark r.row (pulse 64 (21+k)) (r.pos 0 64 (21+k)) :=
    v.field.mark (21+k)
  rw [←w] at z
  constructor
  · rw [sample,phase,Ruler.output]
    exact Flow.flipOutput z.same z.diff _ _
  rw [flag,flag,phase,Ruler.pause]
  have h := Flow.opposite v.high (by decide : (-33:Int)+1<↑(0:Nat))
    z.same z.diff (tick n)
  exact (show ∀a b : Nat,(a=0 ↔ b≠0) → decide (a=0)=(!decide (b=0)) by
    intro i j l;by_cases y : j=0 <;> simp [y] at l ⊢ <;> simp [l]) _ _ h

theorem probes (v : Valid r 0 64) (h : Holds r.row p q a b e) : Probe r p q a b e := by
  have z (n : Nat) :
      Flow.output r.row 0 (-33) (tick n) 0=answer r.row (8192*(16384*n)) := by
    rw [Flow.output,Flow.date,Flow.site,Int.natCast_zero,Int.sub_zero]
    rfl
  refine ⟨fun n => proceeds v.high (by decide) v.left _,z,?_,whereAt v,
    counter (fun n k => (variation v n k).1),counter (fun n k => (variation v n k).2)⟩
  intro n
  have t := periodic h (16384*n)
  rw [z,t.read,t.control]

theorem Probe.fire (v : Probe r p q a b e) (n k : Nat) :
    let i := r.pos 0 64 (21+k)
    let t := Flow.date r.row 0 (-33) (tick n) (slot r k)
    Flow.Transfer r.row i t (Flow.pause r.row 0 (-33) (tick n) (slot r k)) ∧
    right r.row t i=sample r n k ∧
    Flow.output r.row 0 (-33) (tick n) (slot r k+1)=
      (right r.row t (i-1) ^^ sample r n k) := by
  dsimp only
  rw [←v.sites]
  exact ⟨(v.chain n).issued _,rfl,(v.chain n).handoff _⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program.Drive.Return.Selector
