import Rule30.TwoRenewSignReuse
import Rule30.TwoDuplex

/-!
One parity header followed by the reusable radix-four bank.
A low command selects INC and a high command selects DEC.
The output is a zero flag together with a shifted representation
of the positive values. Thus a following DECJZ can consume the
result without any access to the input register.
-/
namespace Rule30.Two.Renewal.Sign
open Feedback.Five Feedback.Five.OutPort
open Routing Routing.Op

def odd (n : Nat) := decide (n%2=1)
def cmd (n : Nat) : Duplex.Gate := ⟨false,true,!odd n,!odd n⟩
def header (n : Nat) : Op := ⟨8,16,(cmd n).word,8⟩
def main (x : Row) : Row := fun i => run x 8 (i-8)
def tape (n k : Nat) (y : Row) := (header n).load (OutPort.tape (bank (n/2) k) y)
def result (n : Nat) (d : Bool) := if d then n-1 else n+1

def signalled (x : Row) (k : Nat) := start (main x) k 0
def parity (x : Row) := main x 4
def rawInput (x : Row) (k : Nat) := 2*input (main x) k+(!x (-14)).toNat
def residual (x : Row) (k : Nat) :=
  if signalled x k then 0 else 2*output (main x) k+(!parity x).toNat
def value (x : Row) (k : Nat) := if signalled x k then 0 else residual x k+1

def Ready (x : Row) (n k : Nat) (y : Row) := LeftEq x (tape n k y) ∧ x 1=true

theorem safe (n : Nat) : (header n).Safe := by
  refine ⟨by change 8≤8;decide,by change 16≤2*8;decide,?_⟩
  intro i j
  simp [Op.guard,Op.reach,header,Packet.agree,Plan.Packed.ones]

variable {n k : Nat} {x y : Row}

theorem Ready.head (h : Ready x n k y) :
    x (-14)=(!odd n) ∧ parity x=(!odd n) ∧ main x 0=x 0 ∧
    Armed (main x) (bank (n/2) k) y := by
  obtain ⟨r,e⟩ := readied (safe n) h.1
  have a : Duplex.At x 0 (cmd n) := by
    refine ⟨?_,h.2⟩
    intro i l
    exact (r i l).symm
  obtain ⟨p,q,v⟩ := a.run
  rw [show (cmd n).emit (x 0)=(!odd n) by cases x 0 <;> rfl] at p
  rw [show (cmd n).next (x 0)=x 0 by cases x 0 <;> rfl] at q
  refine ⟨a.raw.2.2.1,p,q,?_,v⟩
  intro i l
  have g := e i l
  change run x 8 (i+8-16)=_ at g
  rw [show i+8-16=i-8 by omega] at g
  exact g

theorem Ready.release (h : Ready x n k y) (l : n/2<4^k) :
    LeftEq (start (main x) k) y ∧ signalled x k=decide (result n (x 0)=0) ∧
    start (main x) k 1=true := by
  obtain ⟨_,_,v,a⟩ := h.head
  obtain ⟨b,c,d⟩ := terminal a l
  refine ⟨b,?_,d⟩
  rw [signalled,c,v]
  cases x 0 <;> simp [result] <;> omega

theorem Ready.read (h : Ready x n k y) (l : n/2<4^k) :
    rawInput x k=n ∧ value x k=result n (x 0) ∧
    residual x k=result n (x 0)-1 ∧ signalled x k=decide (value x k=0) := by
  obtain ⟨o,p,w,a⟩ := h.head
  obtain ⟨i,_,z⟩ := arithmetic a l
  have r := (h.release l).2.1
  have q : rawInput x k=n := by
    rw [rawInput,i,o,Bool.not_not]
    by_cases g : n%2=1 <;> simp [odd,g] <;> omega
  have f : residual x k=result n (x 0)-1 := by
    rw [residual,p,Bool.not_not]
    rw [w,←signalled,r] at z
    rw [r]
    by_cases u : result n (x 0)=0
    · simp [u]
    simp only [decide_eq_false u,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,if_false] at z ⊢
    by_cases g : n%2=1 <;> cases b : x 0 <;> simp [odd,g,b,result] at z u ⊢ <;> omega
  have v : value x k=result n (x 0) := by
    rw [value,f,r]
    split <;> simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;> omega
  exact ⟨q,v,f,by rw [v,r]⟩

end Rule30.Two.Renewal.Sign
