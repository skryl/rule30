import Rule30.DoubleRelayGuardTile

/-!
A radix-four debit in which every newly written high bit becomes
a physical command. The second digit in each pair contains only
the high bit of the input digit. It admits the new high as a borrow
exactly when the old high was zero.
-/
namespace Rule30.Two.Renewal.Sign
open Feedback.Five Feedback.Five.OutPort
open Routing.Op (LeftEq)

def low (a : Nat) : Digit := ⟨a%4,by omega⟩
def check (d : Digit) : Digit := ⟨d.val/2,by omega⟩

def bank (a : Nat) : Nat → List Digit
  | 0 => []
  | k+1 => low a :: check (low a) :: bank (a/4) k

def next (x : Row) := OutPort.step (OutPort.step x)
def start (x : Row) (k : Nat) := front x (2*k)

def input (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => opened x+4*input (next x) k

def output (x : Row) : Nat → Nat
  | 0 => 0
  | k+1 => digit (close x)+4*output (next x) k

def admit (d : Digit) (v : Bool) := v && decide (d.val<2)

theorem length (a k : Nat) : (bank a k).length=2*k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [bank,List.length_cons,List.length_cons,ih,Nat.mul_succ]

theorem origin (x : Row) : start x 0=x := frontZero _

theorem advance (x : Row) (k : Nat) : start x (k+1)=start (next x) k := by
  rw [start,Nat.mul_succ,frontStep,frontStep]
  rfl

theorem marker (d : Digit) (p : Bool) : sign (check d) p=admit d p := by
  decide +revert +kernel

theorem digit_law (d : Digit) (p : Bool) :
    admit d (sign d p)=(p && decide (d.val=0)) ∧
    minus d p+p.toNat=d.val+4*(admit d (sign d p)).toNat := by
  decide +revert +kernel

variable {a k : Nat} {x y : Row} {d : Digit} {ds : List Digit}

theorem pair (h : Armed x (d :: check d :: ds) y) :
    opened x=d.val ∧ digit (close x)=minus d (x 0) ∧
    OutPort.step x 0=close x 4 ∧ opened (OutPort.step x)=d.val/2 ∧
    next x 0=admit d (close x 4) ∧ next x 0=(x 0 && decide (d.val=0)) ∧
    digit (close x)+(x 0).toNat=d.val+4*(next x 0).toNat ∧
    Armed (next x) ds y := by
  have e := h.read
  have p := h.next.1
  have u : next x 0=admit d (sign d (x 0)) := by
    rw [next,p.next.2,h.next.2,marker]
  obtain ⟨b,r⟩ := digit_law d (x 0)
  exact ⟨e.1,e.2.1,h.next.2.trans e.2.2.high.symm,p.read.1,
    by rw [e.2.2.high,u],u.trans b,by rw [e.2.1,u,r],p.next.1⟩

theorem arithmetic (h : Armed x (bank a k) y) (l : a<4^k) :
    input x k=a ∧ start x k 0=(x 0 && decide (a=0)) ∧
      output x k+(x 0).toNat=a+4^k*(start x k 0).toNat := by
  induction k generalizing a x with
  | zero =>
    rw [Nat.pow_zero] at l
    simp [show a=0 by omega,origin,input,output]
  | succ k ih =>
    rw [bank] at h
    rw [Nat.pow_succ] at l
    obtain ⟨o,_,_,_,_,b,r,g⟩ := pair h
    obtain ⟨i,j,w⟩ := ih g ((Nat.div_lt_iff_lt_mul (by decide)).mpr l)
    rw [input,output,advance,o,i,Nat.pow_succ]
    unfold low at b r ⊢
    dsimp only at b r ⊢
    refine ⟨by omega,?_,?_⟩
    · rw [j,b,Bool.and_assoc]
      have z : (decide (a%4=0) && decide (a/4=0))=decide (a=0) := by
        apply Bool.eq_iff_iff.mpr;simp;omega
      rw [z]
    rw [Nat.mul_comm (4^k),Nat.mul_assoc]
    omega

theorem terminal (h : Armed x (bank a k) y) (l : a<4^k) :
    LeftEq (start x k) y ∧ start x k 0=(x 0 && decide (a=0)) ∧ start x k 1=true := by
  have t := h.finish
  rw [length] at t
  exact ⟨t.1,(arithmetic h l).2.1,t.2⟩

end Rule30.Two.Renewal.Sign
