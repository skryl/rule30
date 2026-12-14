import Rule30.WatchHeadEquityClock
import Rule30.WatchHeadCarry

/-!
Storage is a finite bitmap with implicit zeros at higher indices.
At equality allocate its least zero and charge the index. The two
amounts share a signed origin stored in the separate hidden bank.
-/
namespace Rule30.HeadSlots

def low (n : Nat) : Nat :=
  if n=0 ∨ n%2=1 then 0 else low (n/2)+1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def free (x : Nat) := low (x+1)

theorem least (i m : Nat) : low (2^i*(2*m+1))=i := by
  induction i with
  | zero => rw [Nat.pow_zero,Nat.one_mul,low,if_pos (by omega)]
  | succ i ih =>
    have a := Nat.mul_pos (Nat.two_pow_pos i) (show 0<2*m+1 by omega)
    rw [Nat.pow_succ,show 2^i*2*(2*m+1)=2*(2^i*(2*m+1)) by
      rw [Nat.mul_comm (2^i) 2,Nat.mul_assoc]]
    rw [low,if_neg (by omega),show 2*(2^i*(2*m+1))/2=2^i*(2*m+1) by omega,ih]

theorem index (x : Nat) : ∃ m,x+1=2^free x*(2*m+1) := by
  obtain ⟨i,m,e⟩ := Ruler.decompose (x+1) (by omega)
  exact ⟨m,by rw [free,e,least]⟩

theorem higher {x i m : Nat} (h : x+1=2^i*(m+1)) : i≤free x := by
  obtain ⟨k,a,u⟩ := Ruler.decompose (m+1) (by omega)
  rw [free,h,u,←Nat.mul_assoc,←Nat.pow_add,least]
  omega

theorem before {x i m : Nat} (h : x+1=2^i*(m+1)) (k : Nat) (l : k<i) :
    x.testBit k=true := by
  rw [Nat.mul_succ] at h
  have t := Nat.two_pow_pos i
  have e : x=2^i*m+(2^i-1) := by omega
  rw [e,Nat.testBit_two_pow_mul_add m (by omega) k,if_pos l,Nat.testBit_two_pow_sub_one,
    decide_eq_true l]

theorem first (x : Nat) :
    x.testBit (free x)=false ∧ ∀ k<free x,x.testBit k=true := by
  obtain ⟨m,h⟩ := index x
  refine ⟨?_,before h⟩
  rw [Nat.mul_succ] at h
  generalize free x=i at h ⊢
  have t := Nat.two_pow_pos i
  rw [show x=2^i*(2*m)+(2^i-1) by omega,
    Nat.testBit_two_pow_mul_add (2*m) (by omega) i,if_neg (by omega),Nat.sub_self,
    Nat.testBit_zero,decide_eq_false (by omega)]

theorem allocated (x k : Nat) :
    (x+2^free x).testBit k=(if k=free x then true else x.testBit k) := by
  obtain ⟨m,h⟩ := index x
  generalize free x=i at h ⊢
  have p := Nat.two_pow_pos i
  have a : x=2^i*(2*m)+(2^i-1) := by rw [Nat.mul_succ] at h;omega
  have b : x+2^i=2^i*(2*m+1)+(2^i-1) := by omega
  change (x+2^i).testBit k=(if k=i then true else x.testBit k)
  rw [b,a,Nat.testBit_two_pow_mul_add (2*m+1) (by omega) k,
    Nat.testBit_two_pow_mul_add (2*m) (by omega) k]
  by_cases l : k<i
  · rw [if_pos l,if_pos l,if_neg (by omega)]
  rw [if_neg l,if_neg l]
  by_cases e : k=i
  · rw [if_pos e,e,Nat.sub_self,Nat.testBit_zero,decide_eq_true (by omega)]
  rw [if_neg e,show k-i=(k-i-1)+1 by omega,Nat.testBit_succ,Nat.testBit_succ,
    show (2*m+1)/2=2*m/2 by omega]

theorem farther (x : Nat) : free x<free (x+2^free x) := by
  obtain ⟨m,h⟩ := index x
  have a : x+2^free x+1=2^(free x+1)*(m+1) := by
    rw [Nat.mul_succ] at h
    rw [Nat.pow_succ,Nat.mul_succ,←Nat.mul_assoc (2^free x) 2 m] at *
    omega
  exact higher a

end Rule30.HeadSlots
