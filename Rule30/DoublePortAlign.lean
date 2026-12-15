import Rule30.Center
import Rule30.Ruler

/-!
An adaptive moving reader. Compare the observed row to itself one
period later. The rightmost difference is the carry. Its current
value tells us whether to advance by this period before doubling it.
Neither a reference trajectory nor the elapsed time is an input.
-/
namespace Rule30.Double.Depth
open Ruler

/-- The upper rays return every 4096 ticks. Every carry ray begins
at zero. A leftmost one bounds the search for each carry. -/
structure Meter (x : Row) (width : Nat) : Prop where
  edge : ∃ a : Int, -↑width≤a ∧ Center.Edge x a
  cycle : ∀ p : Nat, 4096 ∣ p → ∀ i≥(0:Int), frame x p i=x i
  dark : ∀ p : Nat, 4096 ∣ p → ∀ j : Int, Rightmost (frame x p) x j → x j=false

def detect (x : Row) (width p : Nat) : Int :=
  -↑(Odometer.first (fun i => frame x p (-↑i) ^^ x (-↑i)) (width+2*p))

def skip (x : Row) (width p : Nat) := if x (detect x width p) then p else 0

def align (x : Row) (width p : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let u := skip x width p
    u+align (frame x u) width (p+p) k

private theorem detect_eq {x : Row} {width p : Nat} {j : Int}
    (a : -(↑width:Int)-2*↑p≤j) (b : j≤0) (g : Rightmost (frame x p) x j) :
    detect x width p=j := by
  let v := fun i : Nat => frame x p (-↑i) ^^ x (-↑i)
  let n := Odometer.first v (width+2*p)
  obtain ⟨l,h,k⟩ := Odometer.first_spec v (width+2*p)
  change -(↑n:Int)=j
  change n≤width+2*p at l
  change v n=false → n=width+2*p at k
  by_cases e : j< -↑n
  · have off : v n=false := by unfold v;rw [g.2 _ e,Bool.xor_self]
    have := k off
    omega
  by_cases f : -(↑n:Int)<j
  · have z : v (-j).toNat=false := h _ (by change (-j).toNat<n;omega)
    unfold v at z
    rw [show -(↑(-j).toNat:Int)=j by omega] at z
    exact False.elim (g.1 ((show ∀ x y : Bool, (x ^^ y)=false → x=y by decide) _ _ z))
  omega

variable {x : Row} {width p : Nat} (h : Meter x width) (pos : 0<p) (clock : 4096 ∣ p)
include h pos clock

/-- The current row and the original seed have exactly the same carry
location, including after arbitrarily many commands. -/
theorem live (t : Nat) :
    let j := detect (frame x t) width p
    Rightmost (frame x p) x j ∧ x j=false := by
  obtain ⟨a,l,e⟩ := h.edge
  have f : frame x p (a-2*↑p)≠x (a-2*↑p) := by
    rw [frame,show a-2*↑p+↑p=a-↑p by omega,(e.after p).1,e.2 _ (by omega)]
    decide
  obtain ⟨j,g⟩ := exists_rightmost (x:=frame x p) (y:=x) (r:=0)
    (fun r => f (congrFun r _)) (fun i hi => h.cycle p clock i (by omega))
  have b : j≤0 := by
    apply Int.le_of_not_gt
    intro k
    exact g.1 (h.cycle p clock j (by omega))
  have lo : -(↑width:Int)-2*↑p≤j := by
    apply Int.le_of_not_gt
    intro k
    exact f (g.2 _ (by omega))
  have u := front g t
  rw [← add,Nat.add_comm,add] at u
  rw [detect_eq lo b u]
  exact ⟨g,h.dark _ clock _ g⟩

private theorem even (n : Nat) :
    (p+p) ∣ p*n+skip (frame x (p*n)) width p := by
  let j := detect (frame x (p*n)) width p
  obtain ⟨g,z⟩ := live h pos clock (p*n)
  have low (k : Nat) : frame x (p*k) j=decide (k%2=1) := by
    induction k with
    | zero => rw [Nat.mul_zero,origin];exact z
    | succ k ih =>
      have e := (front g (p*k)).1
      rw [← add,Nat.add_comm p] at e
      rw [Nat.mul_succ]
      exact (show ∀ b c : Bool, b≠c → b=(!c) by decide) _ _ e |>.trans
        (by rw [ih];by_cases a : k%2=1 <;> simp [a] <;> omega)
  change (p+p) ∣ p*n+(if frame x (p*n) j then p else 0)
  rw [low]
  by_cases a : n%2=1
  · rw [if_pos (by simpa using a)]
    refine ⟨n/2+1,?_⟩
    rw [Nat.add_mul,← Nat.mul_add,← Nat.mul_succ,show n.succ=n/2+1+(n/2+1) by omega]
  rw [if_neg (by simpa using a),Nat.add_zero]
  exact ⟨n/2,by rw [Nat.add_mul,← Nat.mul_add,show n/2+n/2=n by omega]⟩

theorem aligned (t k : Nat) (d : p ∣ t) :
    p*2^k ∣ t+align (frame x t) width p k := by
  induction k generalizing t p with
  | zero => simpa [align]
  | succ k ih =>
    let u := skip (frame x t) width p
    have e : p+p ∣ t+u := by
      obtain ⟨n,rfl⟩ := d
      exact even h pos clock _
    rw [align,← Nat.add_assoc,← add,Nat.pow_succ',← Nat.mul_assoc,Nat.mul_two]
    exact ih (by omega) (Nat.dvd_add clock clock) (t+u) e

end Rule30.Double.Depth
