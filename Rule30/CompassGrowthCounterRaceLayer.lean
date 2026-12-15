import Rule30.CompassGrowthCounterRaceDevice

/-!
The new X label has a fixed site in the periodic medium. At
exhaustion the lower discrepancy itself reaches this site. One
ordinary Rule 30 update writes the selected exit. The new Y
label uses the same fixed contact as the original comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
open Queue.Flare (bit)

def margin (s u w n : Nat) := u+fee n+s*(n+w)
def port (s u w n : Nat) : Int := -44-286*↑(margin s u w n)

variable {s u w : Nat} (d : Device s u w) (n : Nat)
variable {a b i x y : Nat}

theorem contact (p : 0<s) (l : a=i+(u+fee n)+s*(x+(n+w))) (m : i≤b) :
    let j := port s u w n
    let z := run (seed a b) (286*i)
    z j=decide (x=0) ∧ z (j+2)=true ∧ step z (j+1)=decide (x≠0) ∧
      ∀ v,step (Growth.replace z j v) (j+1)=(!v) := by
  let j := port s u w n
  let z := run (seed a b) (286*i)
  rw [Nat.mul_add s x] at l
  have f := frontY (by omega : i≤a) m
  have g : -44-286*↑(a-i:Nat)=j-286*↑(s*x) := by unfold j port margin;omega
  rw [g] at f
  have top : j+2<14+143*↑(b-i:Nat) := by unfold j port;omega
  have r : z (j+2)=true := by
    rw [show z=run (seed a b) (286*i) by rfl,f.wall _ (by omega) top]
    rw [Queue.Flare.same (j:=-30) (by unfold j port;omega)]
    decide
  have h : z j=decide (x=0) := by
    by_cases e : x=0
    · rw [e,Nat.mul_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero] at f
      have v := f.low
      rw [Queue.Flare.same (j:=-32) (by unfold j port;omega)] at v
      rw [decide_eq_true e]
      exact (by decide : ∀ u : Bool,u≠bit (-32) → u=true) _ v
    have u : 0<s*x := Nat.mul_pos p (by omega)
    rw [show z=run (seed a b) (286*i) by rfl,f.wall _ (by omega) (by omega),
      Queue.Flare.same (j:=-32) (by unfold j port;omega),decide_eq_false e]
    decide
  have update (q : Row) : step q (j+1)=localRule (q j) (q (j+1)) (q (j+2)) := by
    rw [step,Int.add_sub_cancel,show j+1+1=j+2 by omega]
  refine ⟨h,r,?_,?_⟩
  · change step z (j+1)=_
    rw [update,r,h]
    by_cases e : x=0 <;> simp [e,localRule]
  intro v
  change step (Growth.replace z j v) (j+1)=_
  rw [update]
  simp [Growth.replace,r,localRule,show j+2≠j by omega]

def branchX (x y : Nat) (v : Bool) :=
  if v then second d n (x-1) y else filling d n 0 y

def branchY (x y : Nat) (v : Bool) :=
  if v then lift d n ⟨d.stopLabel,x,0⟩ else first d n x (y-1)

theorem chooseX (p : 0<s) (l : a=i+(u+fee n)+s*(x+(n+w))) (m : i≤b) :
    let v := step (run (seed a b) (286*i)) (port s u w n+1)
    v=decide (x≠0) ∧ branchX d n x y v=Two.step (table d n) (first d n x y) := by
  dsimp only
  rw [(contact n p l m).2.2.1]
  cases x <;> simp [Two.step,table,branchX,first,second,filling]

theorem chooseY (p : 0<s) (l : i≤a) (m : b=i+s*y) :
    outputY (probeY a b i)=decide (y=0) ∧
      branchY d n x y (outputY (probeY a b i))=Two.step (table d n) (second d n x y) := by
  rw [(yGate l (by omega : i≤b)).1]
  cases y with
  | zero => simp [m,branchY,Two.step,table,second,lift]
  | succ y =>
    rw [Nat.mul_succ] at m
    simp [show i≠b by omega,branchY,Two.step,table,second,first]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Layer
