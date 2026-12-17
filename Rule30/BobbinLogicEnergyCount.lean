import Rule30.BobbinLogicEnergyGrow

/-! Integer counts on the complete tree of entering phases. No
independence assumption is made about actual autonomous FIFO runs. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Energy
open Action (below)
open Branch (sec)
set_option Elab.async false

def count : Nat → (Tape → Nat) → Tape → Nat
  | 0,f,w => f w
  | n+1,f,w => sum (fun i => count n f (sec w i))

abbrev Cost := Tape → Nat

theorem sum.scale (a : Nat) (f : Digit → Nat) :
    sum (fun i => a*f i)=a*sum f := by simp only [sum,Nat.mul_add]

theorem sum.mono {f g : Digit → Nat} (h : ∀i,f i≤g i) : sum f≤sum g := by
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)

theorem sum.one (f : Digit → Nat) (i : Digit) : f i≤sum f := by
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +revert
  unfold sum
  rcases a with rfl|rfl|rfl|rfl|rfl <;> omega

theorem count.const (n : Nat) (w : Tape) (k : Nat) :
    count n (fun _ => k) w=5^n*k := by
  induction n generalizing w with
  | zero => rw [Nat.pow_zero,Nat.one_mul,count]
  | succ n ih =>
    simp only [count,ih,sum,Nat.pow_succ',Nat.mul_assoc]
    omega

theorem count.massEq (n : Nat) (w : Tape) :
    count n mass w=5^n*mass w := by
  induction n generalizing w with
  | zero => rw [Nat.pow_zero,Nat.one_mul,count]
  | succ n ih =>
    simp only [count,ih,sum.scale,fair,Nat.pow_succ,Nat.mul_assoc]

theorem count.mono (n : Nat) (w : Tape) {f g : Cost} (h : ∀u,f u≤g u) :
    count n f w ≤ count n g w := by
  induction n generalizing w with
  | zero => exact h w
  | succ n ih => exact sum.mono (fun i => ih (sec w i))

theorem count.one (f : Cost) (w s : Tape) :
    f (below w s)≤count s.length f w := by
  induction s generalizing w with
  | nil => exact Nat.le_refl _
  | cons i s ih =>
    exact Nat.le_trans (ih (sec w i)) (sum.one (fun j => count s.length f (sec w j)) i)

theorem count.add (n : Nat) (w : Tape) (f g : Cost) :
    count n (fun u => f u+g u) w=count n f w+count n g w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [count,ih,sum.add]

theorem count.scale (n : Nat) (w : Tape) (a : Nat) (f : Cost) :
    count n (fun u => a*f u) w=a*count n f w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp only [count,ih,sum.scale]

theorem count.concat (n m : Nat) (f : Cost) (w : Tape) :
    count n (count m f) w=count (n+m) f w := by
  induction n generalizing w with
  | zero => rw [Nat.zero_add,count]
  | succ n ih => simp only [Nat.succ_add,count,ih]

def alive (w : Tape) := if mass w=0 then 0 else 1

theorem alive.le (w : Tape) : alive w≤mass w := by unfold alive;split <;> omega

theorem alive.window (w : Tape) (k : Nat) : count k alive w ≤ 5^k*alive w := by
  by_cases h : mass w=0
  · have e := count.mono k w alive.le
    rw [count.massEq,h,Nat.mul_zero] at e
    omega
  have a (v : Tape) : alive v≤1 := by unfold alive;split <;> omega
  have e := count.mono k w a
  rw [count.const] at e
  rw [alive,if_neg h]
  exact e

theorem alive.later (w : Tape) (n k : Nat) :
    count (n+k) alive w ≤ 5^k*count n alive w := by
  have e := count.mono n w (fun u => alive.window u k)
  rwa [count.concat,count.scale] at e

end Rule30.ForwardLoom.Bobbin.Fifo.Energy
