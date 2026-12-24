import Rule30.Period20MemoryBankLaunch

/-! A common return bound independent of the input and an unbounded ruler on the same line. The return bound need not be the least period. -/
namespace Rule30.Period20.Memory
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

namespace Bank
open Packet (Has trit)

def Fixed (x : Row) (a : Int) (n : Nat) : Prop := ∀j≥a,frame x n j=x j

variable {x : Row} {a : Int} {n : Nat}

theorem Fixed.multiple (h : Fixed x a n) (k : Nat) : Fixed x a (n*k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Fixed,Ruler.origin];exact fun _ _ => rfl
  | succ k ih =>
    intro j l
    rw [Nat.mul_succ,Ruler.add,Ruler.same ih n j l,h _ l]

theorem Fixed.pull (h : Fixed x a n) : Fixed x (a-1) (n*2) := by
  intro j l
  by_cases u : a≤j
  · exact h.multiple 2 j u
  have e : ∀i>j,frame x n i=x i := fun i q => h _ (by omega)
  by_cases p : frame x n j=x j
  · have g : Fixed x j n := by
      intro i b
      by_cases r : i=j
      · rwa [r]
      exact e i (by omega)
    exact g.multiple 2 j (by omega)
  have f := (Ruler.front (x:=frame x n) (y:=x) (j:=j) ⟨p,e⟩ n).1
  rw [Nat.mul_two,Ruler.add]
  exact (show ∀b c d : Bool,b≠c → c≠d → b=d by decide) _ _ _ f p

theorem Fixed.tower (h : Fixed x a n) (d : Nat) :
    Fixed x (a-↑d) (n*2^d) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,show a-↑(d+1:Nat)=a-↑d-1 by omega]
    exact ih.pull

variable (z y : Bool)

theorem whole : Fixed (input z y) 17 10240 := by
  have p := (begins z y).visits 4
  have q := (begins z y).down 4
  change count (frame (input z y) 10240)=(count (input z y)+3*4)%4 at q
  have u : frame (input z y) 10240 18=input z y 18 := p.2
  intro j l
  by_cases a : 19≤j
  · exact (p.1 j a).trans ((begins z y j a).symm)
  rcases (show j=17 ∨ j=18 by omega) with rfl|rfl
  · unfold count at q
    rw [u] at q
    exact (show ∀a b c : Bool,
      2*a.toNat+c.toNat=(2*b.toNat+c.toNat+3*4)%4 → a=b by decide) _ _ _ q
  exact u

def beats := 2560*2^36
def epoch (i m : Nat) := 12*(beats*2^i)*m

theorem periodic (i m : Nat) : Fixed (input z y) (-19) (epoch i m) := by
  have a := (((whole z y).tower 36).multiple 3).multiple (2^i*m)
  unfold epoch beats
  rw [←Nat.mul_assoc, Nat.mul_assoc (12*(2560*2^36)) (2^i) m]
  exact a

theorem region (i m : Nat) : Fixed (input z y) (-19-↑i) (epoch i m) := by
  have a := periodic z y 0 1
  rw [epoch,Nat.pow_zero,Nat.mul_one,Nat.mul_one] at a
  rw [epoch,←Nat.mul_assoc]
  exact (a.tower i).multiple m

theorem reset : Fixed (afterLaunch z y) 0 (12*beats) := by
  have a := periodic z y 0 1
  rw [epoch,Nat.pow_zero,Nat.mul_one,Nat.mul_one] at a
  intro j l
  rw [aligned,Nat.add_comm,Ruler.add,Ruler.same a 24 _ (by omega)]
  rfl

def engine : Ruler.Engine where
  x := afterLaunch z y
  period := beats
  delay := 0
  flag := flag z y
  fast := by decide
  reset := reset z y
  left := tape z y
  launch := by rw [Nat.mul_zero,Int.natCast_zero];exact ready z y

end Bank

end Rule30.Period20.Memory
