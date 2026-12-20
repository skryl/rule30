import Rule30.BobbinLogicReturnValuationProgram

/-! Uniform obstruction to pumping a periodic prefix. Depth d+1
gives one fixed binary suffix. Arbitrarily long repeated prefixes
make the source exhaust, yet every period smaller than 5^d fails
within at most four repetitions. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
open HiddenTile.Ivy.Fifo (Word line)
open Tail.Trio (digit)
open Valuation (Run)
set_option Elab.async false

def count (d n : Nat) := 5^d*(5*n+1)+3

theorem shift (d n : Nat) : count (d+1) n=5*(5^d*(5*n+1))+3 := by
  rw [count,Nat.pow_succ]
  ac_rfl

theorem yes (d n : Nat) : Run (d+1) .strip (count d n) true := by
  induction d with
  | zero =>
    rw [show count 0 n=5*n+digit 2 by change 1*(5*n+1)+3=5*n+4;omega]
    exact .stop (i:=2) rfl
  | succ d ih =>
    rw [shift]
    apply Tail.Trio.Branch.Ends.step (D:=Valuation.op) (N:=Valuation.next) (T:=Valuation.result)
      (s:=.strip) (i:=0) (o:=Valuation.drop) rfl
    change Run _ .strip (1*(5^d*(5*n+1))+3) true
    rw [Nat.one_mul]
    exact ih

theorem no (d n e : Nat) (a : 0<e) (l : e<5^d) :
    ∃k, 1≤k ∧ k≤4 ∧ Run (d+1) .strip (count d n+e*k) false := by
  induction d generalizing e with
  | zero => rw [Nat.pow_zero] at l;omega
  | succ d ih =>
    rw [Nat.pow_succ] at l
    by_cases j : e%5=0
    · obtain ⟨k,u,v,h⟩ := ih (e/5) (by omega) (by omega)
      refine ⟨k,u,v,?_⟩
      rw [show count (d+1) n+e*k=5*(5^d*(5*n+1)+e/5*k)+digit 0 by
        rw [shift,Nat.mul_add 5 _ (_*k),←Nat.mul_assoc 5 (e/5),
          show 5*(e/5)=e by omega,show digit 0=3 by rfl]
        omega]
      apply Tail.Trio.Branch.Ends.step (D:=Valuation.op) (N:=Valuation.next) (T:=Valuation.result)
        (s:=.strip) (i:=0) (o:=Valuation.drop) rfl
      change Run _ .strip (1*(5^d*(5*n+1)+e/5*k)+3) false
      rw [Nat.one_mul,show 5^d*(5*n+1)+e/5*k+3=count d n+e/5*k by
        unfold count;omega]
      exact h
    have c : ∃k, 1≤k ∧ k≤4 ∧ e*k%5=3 := by
      have : e%5=1 ∨ e%5=2 ∨ e%5=3 ∨ e%5=4 := by omega
      rcases this with q|q|q|q
      · exact ⟨3,by omega⟩
      · exact ⟨4,by omega⟩
      · exact ⟨1,by omega⟩
      · exact ⟨2,by omega⟩
    obtain ⟨k,u,v,h⟩ := c
    refine ⟨k,u,v,?_⟩
    rw [show count (d+1) n+e*k=5*(5^d*(5*n+1)+e*k/5+1)+digit 1 by
      rw [shift,show digit 1=1 by rfl];omega]
    exact .stop (i:=1) rfl

def suffix (d : Nat) := Tail.Trio.Branch.compile Valuation.op Valuation.next Valuation.result (d+1) .strip
def word (d n : Nat) := Tail.Trio.tape (suffix d) n
def exhausts (w : Word) := ∃t, line source w t=[]

theorem accepts (d n : Nat) : exhausts (word d (count d n)) :=
  (Tail.Trio.Branch.halts (yes d n)).mpr rfl

theorem rejects (d n e : Nat) (a : 0<e) (l : e<5^d) :
    ∃k, 1≤k ∧ k≤4 ∧ ¬exhausts (word d (count d n+e*k)) := by
  obtain ⟨k,u,v,h⟩ := no d n e a l
  exact ⟨k,u,v,fun g => Bool.false_ne_true ((Tail.Trio.Branch.halts h).mp g)⟩

theorem tall (d n : Nat) : n<count d n := by
  have h : 5*n+1≤5^d*(5*n+1) :=
    Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  unfold count
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Pump
