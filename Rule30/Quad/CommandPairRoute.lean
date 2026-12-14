import Rule30.Quad.CommandPairProgram
import Rule30.Quad.CommandRoute

/-!
Carrying the previous gate's answer across keep and invert commands.
A single edit to that earlier answer determines whether a downstream
implication uses its data bit. The intervening data can change freely.
-/
namespace Rule30.Quad.Command.Pair
open Route (clearTo)
open Fresh (assign)

def passBit (V : Program) : Nat → Bool → Bool
  | 0,b => b
  | k+1,b => apply (current V k).op (passBit V k b) false

def Run (V : Program) (k : Nat) :=
  (∀ i : Fin k, Route.pass (current V i.val).op) ∧
  (current V k).op=.imply ∧ ∀ b, passBit V k b=b

instance (V : Program) (k : Nat) : Decidable (Run V k) := by
  unfold Run Route.pass
  infer_instance

variable {x : Row} {V : Program} {k i : Nat} {p : Bool}

theorem carry (h : Read x V.wire) (z : clearTo V k) :
    run x (k*272) 1=passBit V k (x 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have a := ih (fun i hi => z _ (by omega))
    have y := Route.stage h k
    rw [(current V k).begin] at y
    rw [Nat.succ_mul,run_add,y.pin.2.1,a,passBit]
    rcases z k (by omega) with e|e <;> rw [e] <;> simp only [apply]

theorem connected (h : Read x V.wire) (z : Run V k) :
    let y := run x (k*272)
    y 1=x 1 ∧ port y 6=(!(x 1)) ∧ (enabled y ↔ x 1=true) ∧
    ∀ d, use y d=(!x 1 || d) := by
  have a := carry h (k:=k) (fun i hi => z.1 ⟨i,hi⟩)
  rw [z.2.2] at a
  have b := Route.stage h k
  rw [(current V k).begin,z.2.1] at b
  have e := b.choice (Or.inr (Or.inl rfl))
  have f := b.pin
  rw [a] at e f
  exact ⟨a,f.1,e,f.2.2.1⟩

def Drives (x : Row) (i k : Nat) :=
  prior x (i+k+1)=result x i ∧
  let y := run x (i*272+8)
  (enabled (run y (k*272)) ↔ result x i=true) ∧
  ∀ b, let z := run (assign y 1 b) (k*272)
       z 1=b ∧ port z 6=(!b) ∧ (enabled z ↔ b=true) ∧
       ∀ d, use z d=(!b || d)

theorem drives (h : Input x V.wire p) (i k : Nat) (z : Run (current V (i+1)) k) :
    Drives x i k := by
  have a := live h i
  have t := connected a z
  constructor
  · rw [(computer h (i+k)).2,result,Nat.add_mul,
      show i*272+k*272+8=i*272+8+k*272 by omega,run_add]
    exact t.1
  refine ⟨t.2.2.1,?_⟩
  intro b
  have u := connected (a.replace b) z
  dsimp only at u
  rw [show assign (run x (i*272+8)) 1 b 1=b by simp [assign]] at u
  exact u

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

theorem routes :
    Run (current R 19) 13 ∧ Run (current R 33) 14 ∧
    Run (current R 48) 14 ∧ Run (current R 63) 1 := by decide +kernel

theorem active (h : Input x R.wire true) :
    Drives x 18 13 ∧ Drives x 32 14 ∧ Drives x 47 14 ∧ Drives x 62 1 :=
  ⟨drives h 18 13 routes.1,drives h 32 14 routes.2.1,
    drives h 47 14 routes.2.2.1,drives h 62 1 routes.2.2.2⟩

end Rule30.Quad.Command.Pair
