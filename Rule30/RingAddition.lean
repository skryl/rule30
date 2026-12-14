import Rule30.RingTime
import Rule30.RingOverflow

/-!
A physical arbitrary-width adder, including a compact initial read
at 2^(6n+10)-1. Low bits replace the second input marks in place.
The overflow chooses the activation time of a growing ring.
-/
namespace Rule30.RingScan.Add

def machine (p : Program) (n : Nat) (c : Bool) : Setup :=
  ⟨seed p n c,offset p n c,source p n c,rfl⟩

def binary (a b : Tape) : Program := fun k => digit (a k) (b k)
def value (x : Tape) : Nat → Nat
  | 0 => 0
  | k+1 => value x k+2^k*(x k).toNat

def firstRead (n : Nat) := date (endPos n) 1
def answer (p : Program) (n : Nat) (c : Bool) (i : Nat) :=
  atTime (seed p n c) (firstRead n) i

def marks (x : Tape) : Tape := fun k => x (mark k)

variable {a b : Tape} {n k : Nat} {c : Bool} {p : Program}

theorem observed (p : Program) (n : Nat) (c : Bool) (i : Nat) (hi : i<endPos n) :
    answer p n c i=scan (seed p n c) i :=
  observe _ _ _ _ (by unfold endPos;omega) hi

theorem computed (h : k<n) :
    marks (seed p n c) k=(p k).v ∧
    marks (answer p n c) k=(p k).sum (carry p c k) ∧
    answer p n c (index k+5)=(!carry p c (k+1)) := by
  unfold marks
  rw [observed _ _ _ _ (by unfold mark endPos index;omega),
    observed _ _ _ _ (by unfold endPos index;omega)]
  exact ⟨(literal h).2.1,result h⟩

theorem overflow (p : Program) (n : Nat) (c : Bool) :
    marks (answer p n c) n=carry p c n := by
  rw [marks,observed _ _ _ _ (by unfold mark endPos;omega),final_bit]

theorem total {y : Tape} (h : ∀ i<k, y i =
    (binary a b i).sum (carry (binary a b) c i)) :
    value a k+value b k+c.toNat=
      value y k+2^k*(carry (binary a b) c k).toNat := by
  induction k with
  | zero => simp [value,carry]
  | succ k ih =>
    have z := ih (fun i hi => h i (by omega))
    have q := arithmetic (carry (binary a b) c k) (a k) (b k)
    have w := congrArg (fun i : Nat => 2^k*i) q.2.2
    dsimp only at w
    simp only [Nat.mul_add,← Nat.mul_assoc] at w
    rw [value,value,value,carry,Nat.pow_succ,h _ (by omega)]
    unfold binary at *
    rw [(arithmetic _ _ _).2.1]
    omega

theorem addition (a b : Tape) (n : Nat) (c : Bool) :
    value a n+value b n+c.toNat=
      value (marks (answer (binary a b) n c)) n+
      2^n*(marks (answer (binary a b) n c) n).toNat := by
  rw [overflow]
  exact total (fun _ hi => (computed hi).2.1)

theorem resumed (p : Program) (n : Nat) (c : Bool) (r i : Nat)
    (lo : endPos n≤i) (hi : i<capacity (endPos n) (1+r)) :
    atTime (seed p n c) (time (endPos n) (1+r)+r) i=carry p c n := by
  let d := capacity (endPos n) (1+r)
  have a : 1+r≤d := by unfold d;have := enough (endPos n) (1+r);omega
  have b := Nat.lt_two_pow_self (n:=d)
  have e : time (endPos n) (1+r)+r=date d 1 := by
    change date d (1+r)+r=date d 1
    unfold date
    omega
  rw [e,observe _ _ _ _ (by omega) hi]
  exact tail _ _ _ _ lo

end Rule30.RingScan.Add
