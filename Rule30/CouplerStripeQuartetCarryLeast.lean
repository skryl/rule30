import Rule30.CouplerStripeQuartetCarryOpposite

/-! The target alone keeps the full period. A repeated current
value up to a fixed complement would still contradict the two
bounded runs from the paired certificate. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
variable {x : Row} {s P : Nat} {k : Int}

theorem Source.full (h : Source x s k P) (n : Nat) (r : P=2^n)
    (d a : Nat) (v : Bool) (e : ∀u,a≤u → target x k (u+d)=(target x k u ^^ v)) :
    2*P ∣ d := by
  have many (m : Nat) : ∃w : Bool,∀u,a≤u → target x k (u+d*m)=(target x k u ^^ w) := by
    induction m with
    | zero => exact ⟨false,fun u _ => by simp⟩
    | succ m ih =>
      obtain ⟨w,g⟩ := ih
      refine ⟨w ^^ v,fun u l => ?_⟩
      rw [Nat.mul_succ,←Nat.add_assoc,e _ (by omega),g u l,Bool.xor_assoc]
  apply Classical.byContradiction
  intro bad
  rw [r,Nat.mul_comm,←Nat.pow_succ] at bad
  obtain ⟨j,m,f⟩ := multiple n d bad
  obtain ⟨w,g⟩ := many j
  let u := a+s
  have opposite (i : Nat) : ray x (u+d*j+i) k=(!ray x (u+i) k) := by
    rw [show u+d*j+i=u+i+d*j by omega,f,←r,h.alternate (by unfold u;omega)]
  obtain ⟨i,_,_,z⟩ := (h.later (t:=u) (by unfold u;omega)).switches
    (h.later (t:=u+d*j) (by unfold u;omega)) opposite w
  rw [show u+d*j+i=u+i+d*j by omega,g _ (by unfold u;omega),←Bool.xor_assoc,
    Bool.xor_self,Bool.false_xor] at z
  contradiction

def reg (x : Row) (k : Int) (t : Nat) := fun i : Nat => target x k (t+i)
def setupTime (P : Nat) := 8*(2*P+20)

def Cycle (f : Nat → Bool) (s L : Nat) := ∀i,s≤i → f (i+L)=f i

theorem Source.loop (h : Source x s k P) (z : P%6=2 ∨ P%6=4) :
    Cycle (reg x k s) (setupTime P) (2*P) := by
  intro i l
  unfold reg
  rw [←Nat.add_assoc,h.targetPeriod z (by unfold setupTime at l;omega)]

end Rule30.WriteChain.Quartet
