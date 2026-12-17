import Rule30.BobbinLogicEnergyCount

/-! A bounded concave potential quantifies loss of live branches.
One exceptional growing branch per bounded-mass window suffices. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (below)
open Branch (sec)
set_option Elab.async false

def debt (B m : Nat) := (B-m)*(B-m)
def gap (B m n : Nat) := if B≤n then debt B m else 0
def credit (B : Nat) (w : Tape) := B*B-debt B (mass w)

theorem square (a b : Nat) : 2*a*b≤a*a+b*b := by
  have f {x y : Nat} (l : x≤y) : 2*x*y≤x*x+y*y := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.mul_assoc,Nat.mul_add,Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add d,Nat.mul_comm d x]
    omega
  rcases Nat.le_total a b with l|l
  · exact f l
  rw [Nat.mul_right_comm,Nat.add_comm]
  exact f l

theorem tangent (B m n : Nat) :
    debt B m+gap B m n+2*(B-m)*m ≤ debt B n+2*(B-m)*n := by
  by_cases h : B≤m
  · simp [gap,debt,Nat.sub_eq_zero_of_le h]
  let a := B-m
  let b := B-n
  have e : m+a=B := by unfold a;omega
  unfold gap
  split
  · next l =>
    have r := Nat.mul_le_mul_left (2*a) (show m+a≤n by omega)
    rw [Nat.mul_add,Nat.mul_assoc 2 a a] at r
    change a*a+a*a+2*a*m ≤ b*b+2*a*n
    omega
  · next l =>
    have u : n+b=B := by unfold b;omega
    have r : 2*a*m+2*a*a=2*a*n+2*a*b := by rw [←Nat.mul_add,←Nat.mul_add,e,u]
    rw [Nat.mul_assoc 2 a a] at r
    have t := square a b
    change a*a+0+2*a*m≤b*b+2*a*n
    omega

theorem credit.identity (B : Nat) (w : Tape) : credit B w + debt B (mass w)=B*B :=
  Nat.sub_add_cancel (Nat.mul_le_mul (Nat.sub_le ..) (Nat.sub_le ..))

theorem credit.bound (B : Nat) (w : Tape) : credit B w≤2*B*mass w := by
  have h := credit.identity B w
  unfold debt at h
  rw [Nat.mul_assoc]
  rcases Nat.le_total B (mass w) with l|l
  · have a := Nat.mul_le_mul_left B l
    omega
  have e : mass w+(B-mass w)=B := by omega
  have a := congrArg (fun t => B*t) e
  have b := congrArg (fun t => (B-mass w)*t) e
  dsimp only at a b
  rw [Nat.mul_add] at a
  rw [Nat.mul_add,Nat.mul_comm (B-mass w) B] at b
  have c := Nat.mul_le_mul_right (mass w) (Nat.sub_le B (mass w))
  omega

theorem drift (n B : Nat) (w : Tape) :
    count n (fun u => gap B (mass w) (mass u)) w + count n (credit B) w
      ≤ 5^n*credit B w := by
  have h := count.mono n w (fun u => tangent B (mass w) (mass u))
  simp only [count.add,count.scale,count.const,count.massEq] at h
  have e : count n (credit B) w + count n (fun u => debt B (mass u)) w=5^n*(B*B) := by
    rw [←count.add,show (fun u => credit B u + debt B (mass u))=(fun _ => B*B)
      from funext (credit.identity B),count.const]
  have a := congrArg (fun t=>5^n*t) (credit.identity B w)
  dsimp only at a
  rw [Nat.mul_add] at a
  omega

theorem rise (w : Tape) (k : Nat) (h : 0<mass w) :
    ∃p : Tape,p.length=36*k ∧ 5^k≤mass (below w p) := by
  obtain ⟨s,e,a⟩ := growLength w h k
  obtain ⟨p,i,rfl,l⟩ := Action.split e
  rw [Action.below.append] at a
  change 5^k≤(sec (below w p) i).length at a
  rw [mass.length] at a
  exact ⟨p,l,a⟩

theorem block (k R : Nat) (b : 2*R≤5^k) (w : Tape) :
    R*R*alive w + count (36*k) (credit (2*R)) w
      ≤ 5^(36*k)*credit (2*R) w + R*mass w := by
  have d := drift (36*k) (2*R) w
  unfold alive
  split
  · rw [Nat.mul_zero];omega
  next h =>
    rw [Nat.mul_one]
    by_cases l : R≤mass w
    · have e := Nat.mul_le_mul_left R l
      omega
    obtain ⟨p,e,g⟩ := rise w k (by omega)
    have a := count.one (fun u => gap (2*R) (mass w) (mass u)) w p
    rw [e,gap,if_pos (Nat.le_trans b g)] at a
    have t : R≤2*R-mass w := by omega
    have f : R*R≤debt (2*R) (mass w) := Nat.mul_le_mul t t
    omega

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
