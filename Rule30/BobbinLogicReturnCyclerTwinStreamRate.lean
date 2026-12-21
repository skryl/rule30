import Rule30.BobbinLogicReturnCyclerTwinStreamChronicle
import Rule30.BobbinLogicReturnCyclerTwinStreamCubic

/-! The cubic timer attends to each of two ports per update. Thus
the cost of delaying any fixed bank application is at most quartic. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
set_option Elab.async false

def weight : Template → Nat
  | .text u => u.length+1
  | .copy => 1
  | .append a b => weight a+weight b

def fieldRate (k : Nat) := (8*(k+1)^3)*(allowance+1)+1
def pairRate (k : Nat) := fieldRate k*((front.length+1)+(back.length+1))
def rate (k : Nat) := k*pairRate k+fieldRate k

theorem price {n k : Nat} (h : n≤k) (u : Tape) :
    (timer n u).length+1≤fieldRate k*(u.length+1) := by
  have l : allowance+u.length≤(allowance+1)*(u.length+1) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]
    omega
  have j := Nat.le_trans (cubic n u) (Nat.mul_le_mul
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.succ_le_succ h) 3)) l)
  rw [←Nat.mul_assoc] at j
  rw [fieldRate,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add j (Nat.le_add_left _ _)

theorem pairPrice {n k : Nat} (h : n≤k) :
    (timer n front).length+1+((timer n back).length+1)≤pairRate k := by
  rw [pairRate,Nat.mul_add]
  exact Nat.add_le_add (price h _) (price h _)

theorem holdPrice {n k : Nat} (h : n≤k) : weight (reserve n)≤n*pairRate k+1 := by
  induction n with
  | zero => rw [Nat.zero_mul];exact Nat.le_refl _
  | succ n ih =>
    have a : n≤k := by omega
    have i := ih a
    have j := pairPrice a
    rw [reserve,weight,weight,weight,weight,Nat.succ_mul]
    omega

theorem delayPrice {n k : Nat} (h : n≤k) (t : Template) :
    weight (delay n t)≤rate k*weight t := by
  induction t with
  | text u =>
    rw [delay,weight,weight]
    exact Nat.le_trans (price h _) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  | copy =>
    rw [delay,weight,Nat.mul_one,rate]
    exact Nat.le_trans (holdPrice h) (Nat.add_le_add (Nat.mul_le_mul_right _ h)
      (Nat.le_add_left _ _))
  | append _ _ i j =>
    rw [delay,weight,weight,Nat.mul_add]
    exact Nat.add_le_add i j

def testRate :=
  weight (event 0)+weight (event 1)+weight (event 2)+weight (event 3)+weight (event 4)

theorem testPrice (a : Digit) : weight (event a)≤testRate := by
  have h : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by decide +revert
  unfold testRate
  rcases h with rfl|rfl|rfl|rfl|rfl <;> omega

theorem schedulePrice {n k : Nat} (l : Tape) (h : n+l.length≤k) :
    weight (agenda n l)≤1+l.length*(rate k*testRate) := by
  induction l generalizing n with
  | nil => rw [List.length_nil,Nat.zero_mul];exact Nat.le_refl _
  | cons a l ih =>
    rw [List.length_cons] at h
    have i := ih (n:=n+1) (by omega)
    have j := Nat.le_trans (delayPrice (n:=n) (k:=k) (by omega) (event a))
      (Nat.mul_le_mul_left _ (testPrice _))
    rw [agenda,weight,List.length_cons,Nat.succ_mul]
    omega

def fee (t : Template) (k : Nat) :=
  rate k*weight t + (1+k*(rate k*testRate))

theorem setupPrice (l : Tape) (t : Template) : weight (setup l t)≤fee t l.length := by
  rw [setup,weight,fee]
  exact Nat.add_le_add (delayPrice (Nat.le_refl _) _) (schedulePrice l (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
