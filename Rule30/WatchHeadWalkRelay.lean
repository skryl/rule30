import Rule30.WatchHeadWalkSelect

/-!
Two consecutive writes to the same parent record. Each new value
is the physical reading at the parent's approach. It also selects
one of the two records in the child. The next parent write reverses
both choices. The higher quotient h is completely free.
-/
namespace Rule30.HeadWalk
open HeadContact (Train probe write Reaches)

def size (k : Nat) := 2^(2*k)
def visit (k q : Nat) := size k*(q+1)-1

def parent (k : Nat) := mode (k+1) ^^ owner (k+1)

def send (k h : Nat) (u : Bool) :=
  visit (k+1) (8*h+if u then 0 else 1)

def packet (h : Nat) (u : Bool) := 8*h+if u then 1 else 2

def first (k q : Nat) := visit k (4*q)
def last (k q : Nat) := visit k (4*q+2)

variable {k h q : Nat} {u : Bool}

theorem size_pos (k : Nat) : 0<size k := Nat.two_pow_pos _

theorem at_visit (k q : Nat) : visit k q+1=size k*(q+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (size_pos k) (Nat.succ_pos _))

theorem transmit (k h : Nat) (u : Bool) :
    Change mode (send k h u) (k+1) (parent k) u := by
  let d := 8*h+if u then 0 else 1
  have a : d%4<3 := by unfold d;cases u <;> simp <;> omega
  have p := revise mode (k:=k+1) (q:=d) (at_visit _ _) a
  have g : upper d=false := by
    rw [upper,decide_eq_false_iff_not]
    unfold d;cases u <;> simp <;> omega
  have b : lane mode (k+1) d=parent k ∧ raise (mode (k+1)) d=u := by
    unfold lane pick raise parent
    rw [g]
    unfold d
    cases u <;> simp [show (8*h+1)%4=1 by omega,show 8*h%4=0 by omega]
  rw [b.1,b.2] at p
  exact p

theorem sent (k h : Nat) (u : Bool) :
    send k h u+1=size (k+1)*packet h u := by
  rw [send,at_visit,packet]
  cases u <;> simp [Nat.add_assoc]

theorem parity (h : Nat) (u : Bool) : decide (packet h u%2=1)=u := by
  cases u <;> simp [packet] <;> omega

theorem scale (k : Nat) : size (k+1)=4*size k := weights _

theorem times (k h : Nat) (u : Bool) :
    first k (packet h u)=send k h u+size k ∧
    last k (packet h u)=send k h u+3*size k := by
  let q := packet h u
  have a : first k q + 1=4*size k*q+size k := by
    rw [first,at_visit,Nat.mul_succ,←Nat.mul_assoc,Nat.mul_comm (size k) 4]
  have b : last k q + 1=4*size k*q+3*size k := by
    rw [last,at_visit,show 4*q+2+1=4*q+3 by omega,Nat.mul_add,←Nat.mul_assoc,
      Nat.mul_comm (size k) 4,Nat.mul_comm (size k) 3]
  have c := sent k h u
  rw [scale] at c
  unfold q at *
  omega

theorem reading (k h : Nat) (u : Bool) :
    let x := source (send k h u)
    let d := train.distance (2*k+2)
    Reaches x 0 d ∧ tag x k=u ∧ probe x 0 d=u ∧ write x 0 d=(!u) ∧
      record mode (send k h u+1) (k+1) (parent k)=u := by
  have b : send k h u+1=2^(2*k+2)*packet h u := by
    rw [sent,size,Nat.mul_succ]
  refine ⟨?_,?_,?_,?_,(transmit k h u).fresh⟩
  · rw [source,b];exact train.reaches _ _
  · rw [source,b,tag,train.value,parity]
  · change probe (source _) train.site _=u
    rw [source,b,train.read,parity]
  change write (source _) train.site _=_
  rw [source,b,((train.clear _ _).complement (train.pulse _)
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (train.bounds _).1)),←Train.ray,train.value,parity]

theorem receipt (k q : Nat) :
    tag (source (first k q)) k=(ref k 1 ^^ decide (q%2=1)) ∧
    tag (source (last k q)) k=(ref k 3 ^^ decide (q%2=1)) := by
  rw [source,source,first,last,at_visit,at_visit,size,show 4*q+2+1=4*q+3 by omega,
    sample,sample]
  exact ⟨rfl,rfl⟩

theorem route (k h : Nat) (u : Bool) :
    let q := packet h u
    let a := first k q
    let b := last k q
    bank (source a) k false=((u ^^ mode k) ^^ owner k) ∧
    bank (source b) k false=(u ^^ owner k) ∧
    Change mode a k ((u ^^ mode k) ^^ owner k) (!(u && mode k)) ∧
    Change mode b k (u ^^ owner k) (!u) := by
  let q := packet h u
  have f : upper (4*q)=u ∧ upper (4*q+2)=u := by
    rw [←parity h u]
    unfold upper q
    constructor <;> rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff] <;> omega
  have a : 4*q%4=0 := by omega
  have b : (4*q+2)%4=2 := by omega
  have x := revise mode (k:=k) (q:=4*q) (at_visit _ _) (by omega)
  have y := revise mode (k:=k) (q:=4*q+2) (at_visit _ _) (by omega)
  unfold lane pick raise at x y
  rw [a,f.1,if_pos rfl,if_pos rfl] at x
  simp only [b,f.2,show (2:Nat)≠0 by decide,show (2:Nat)≠1 by decide,if_false] at y
  refine ⟨?_,?_,x,y⟩
  · rw [bank,if_neg (by decide),wire,(receipt _ _).1,parity,mode]
    cases ref k 1 <;> cases ref k 3 <;> cases u <;> rfl
  rw [bank,if_neg (by decide),wire,(receipt _ _).2,parity]
  cases ref k 3 <;> cases u <;> rfl

end Rule30.HeadWalk
