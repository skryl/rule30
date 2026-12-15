import Rule30.ForwardLoomOffset

/-! All scheduling parameters, including the arbitrary number
of delayed full passes, use chronological length alone. -/
namespace Rule30.SparseTag.Offset
open Depth (rounds core odd)

def depth (N : Nat) := rounds (N/28-1)
def amount (N : Nat) := core (N/28-1)/2-1
def first (l : Nat) := (l+1)/2
def last (l : Nat) := l/2
def central (l : Nat) := fields (first l) (last l)
def chosen (m n : Nat) := m=n ∨ m=n+1

variable (d l m n : Nat)

theorem oddPart (a : Nat) :
    rounds (2^d*(2*a+1)-1)=d ∧ core (2^d*(2*a+1)-1)=2*a := by
  induction d with
  | zero => simp only [Nat.pow_zero,Nat.one_mul,Nat.add_sub_cancel,(Depth.even a).1,(Depth.even a).2,and_self]
  | succ d ih =>
    have h : 0<2^d*(2*a+1) := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.pow_succ',Nat.mul_assoc,show 2*(2^d*(2*a+1))-1=2*(2^d*(2*a+1)-1)+1 by omega,
      (odd _).1,(odd _).2,ih.1,ih.2]
    exact ⟨rfl,rfl⟩

theorem recovery : depth (size d l)=d ∧ amount (size d l)=l := by
  rw [depth,amount,size,show 28*(2^d*(2*l+3))/28=2^d*(2*(l+1)+1) by
    rw [show 2*(l+1)+1=2*l+3 by omega];omega,(oddPart d (l+1)).1,(oddPart d (l+1)).2]
  omega

theorem sum : first l+last l=l := by unfold first last;omega

theorem center (h : chosen m n) : central (m+n)=fields m n := by
  unfold chosen at h
  rw [central,show first (m+n)=m by unfold first;omega,
    show last (m+n)=n by unfold last;omega]

theorem existsCentral : chosen (first l) (last l) := by unfold chosen first last;omega

theorem distinguish (b : Bool) (h : m+b.toNat=n+1) : chosen m n := by
  cases b <;> simp [chosen] at * <;> omega

theorem representative : Select.size d (central l)=size d l := by
  rw [central,dimensions,sum]

end Rule30.SparseTag.Offset
