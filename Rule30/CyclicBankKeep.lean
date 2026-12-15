import Rule30.CyclicBankPortEdit
import Rule30.Ruler

/-! Every freely edited pair, including both unequal assignments, is
preserved every 34 ticks on a common moving return. The upper bank
can be arbitrary. The more general bound for width n+1 is 17·2^n. -/
namespace Rule30.CyclicBank
open Plan.Packed
set_option Elab.async false

open Ruler

def Return (x : Row) (p : Nat) (a : Int) := ∀ j≥a, frame x p j=x j

theorem returnLayer (s : Bank) (t : Nat) : frame (run (row s) t) 17=run (row s) t := by
  have h : frame (row s) 17=row s := by
    funext j
    simpa only [frame,Nat.mul_one,Int.natCast_one,Int.mul_one] using returnRow s 1 j
  funext j
  have e : frame (row s) (t+17) (j-↑t)=frame (row s) t (j-↑t) := by
    rw [Nat.add_comm,Ruler.add,h]
  rw [frame,frame,show j-↑t+↑(t+17)=j+↑(17:Nat) by omega,Int.sub_add_cancel,run_add] at e
  exact e

/-- A new rightmost bit on a periodic suffix has the same period. -/
theorem Return.write {x y : Row} {p : Nat} {a : Int}
    (h : Return x p a) (e : ∀ j>a, y j=x j) : Return y p a := by
  intro j l
  by_cases b : y j=x j
  · have z : ∀ k≥j, y k=x k := by
      intro k g
      by_cases c : k=j
      · rw [c,b]
      exact e _ (by omega)
    rw [same z p j (by omega),h j l,b]
  have z : Rightmost y x j := ⟨b,fun k g => e k (by omega)⟩
  have u := (front z p).1
  rw [h j l] at u
  exact (show ∀ a b c : Bool, a≠c → b≠c → a=b by decide) _ _ _ u b

theorem Return.twice {x : Row} {p : Nat} {a : Int}
    (h : Return x p a) : Return x (p*2) (a-1) := by
  rw [Nat.mul_two]
  intro j l
  rw [Ruler.add]
  by_cases b : frame x p j=x j
  · have z : ∀ k≥j, frame x p k=x k := by
      intro k g
      by_cases c : k=j
      · rw [c,b]
      exact h k (by omega)
    rw [same z p j (by omega),b]
  have z : Rightmost (frame x p) x j := ⟨b,fun k g => h k (by omega)⟩
  exact (show ∀ a b c : Bool, a≠b → b≠c → a=c by decide) _ _ _ (front z p).1 b

theorem Return.lower {x : Row} {p : Nat} {a : Int}
    (h : Return x p a) (n : Nat) : Return x (p*2^n) (a-↑n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,show a-↑(n+1)=a-↑n-1 by omega]
    exact ih.twice

theorem Return.repeat {x : Row} {p : Nat} {a : Int}
    (h : Return x p a) (n : Nat) : Return x (p*n) a := by
  induction n with
  | zero => intro k l;rw [Nat.mul_zero,origin]
  | succ n ih =>
    intro k l
    rw [Nat.mul_succ,Ruler.add,same ih p k l,h k l]

/-- Write any n+1 bits reaching west from a, leaving the bank to the east
of a intact. The edited block returns after each common period. -/
theorem keep (s : Bank) (t : Nat) (x : Row) (a : Int)
    (e : ∀ j>a, x j=run (row s) t j) (n k : Nat) :
    Return x (17*2^n*k) (a-↑n) := by
  have h : Return (run (row s) t) 17 a := fun j _ => congrFun (returnLayer s t) j
  exact ((h.write e).lower n).repeat k

theorem pairKeep (s : Bank) (t : Nat) (x : Row) (a : Int)
    (e : ∀ j>a+1, x j=run (row s) t j) (k : Nat) : Return x (34*k) a := by
  have r := keep s t x _ e 1 k
  rw [show a+1-↑(1:Nat)=a by omega] at r
  exact r

end Rule30.CyclicBank
