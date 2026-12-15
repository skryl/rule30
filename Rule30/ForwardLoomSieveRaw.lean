import Rule30.ForwardLoomSieveQuiet

/-! Two independent fields of size 3^d−1, the second copied
with inverted bits, then 2^d clock frames and one flag. -/
namespace Rule30.ForwardLoom.Sieve
open Token

def mode (b : Bool) := if b then E else G
def group (x : Token) (n : Nat) := stream (List.replicate n x)
def train (m k : Nat) (b : Bool) := group U m ++ (group C k ++ token (mode b))
def stage (m k : Nat) (b : Bool) := atPhase 0 (train m k b)

def width (d : Nat) := 3^d-1
def loose (u v : Bits) := true::(u++v.map (!·))
def unit (a : Bool) := a::List.replicate 23 false
def tail (k : Nat) := (List.replicate k (lit 24 1)).flatten
def body (d : Nat) (u v : Bits) := (loose u v).flatMap unit ++ tail (2^d)
def raw (d : Nat) (u v : Bits) (b : Bool) := body d u v ++ token (mode b)
def size (d : Nat) := 24*(2*width d+2^d+2)
def amount (u v : Bits) := (loose u v).count true

theorem group_zero (x : Token) : group x 0=[] := rfl

theorem group_add (x : Token) (m n : Nat) : group x (m+n)=group x m++group x n := by
  unfold group
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,stream_cons,stream_cons,ih,
      List.append_assoc]

theorem group_size (x : Token) (n : Nat) : (group x n).length=(token x).length*n := by
  induction n with
  | zero => rw [group_zero,Nat.mul_zero];rfl
  | succ n ih =>
    rw [group_add,List.length_append,ih,Nat.mul_succ,show group x 1=token x by simp [group,stream]]

theorem mode_size (b : Bool) : (token (mode b)).length=24 := by cases b <;> rfl

theorem train_size (m k : Nat) (b : Bool) : (train m k b).length=8*m+12*k+24 := by
  rw [train,List.length_append,List.length_append,mode_size,group_size,group_size,
    show (token U).length=8 from rfl,show (token C).length=12 from rfl,Nat.add_assoc]

theorem blocked (m k : Nat) : Safe (stage m k false) := by
  let xs := List.replicate m U ++ (List.replicate k C ++ [G])
  have f : stream xs=train m k false := by
    simp only [xs,stream_add,train,group,stream_cons,show stream []=[] from rfl,List.append_nil]
    rfl
  rw [stage,←f]
  apply perpetual _ (by decide)
  · simp [xs]
  simp [xs]

theorem write_units (xs : Bits) :
    ((xs.flatMap unit).length=24*xs.length) ∧
    Sweep 0 (xs.flatMap unit) 0 (group U (xs.count true)) := by
  induction xs with
  | nil => exact ⟨rfl,idle _⟩
  | cons b xs ih =>
    rw [List.flatMap_cons,List.length_append,ih.1,show (unit b).length=24 from rfl,
      List.length_cons,List.count_cons,Nat.add_comm (xs.count true),group_add]
    refine ⟨by omega,?_⟩
    have h : Sweep 0 (unit b) 0 (group U (if b==true then 1 else 0)) := by
      cases b <;> exact check 0 (unit _) (by decide +kernel)
    exact h.join ih.2

theorem write_clock (k : Nat) :
    (tail k).length=24*k ∧ Sweep 0 (tail k) 0 (group C k) := by
  induction k with
  | zero => exact ⟨rfl,idle _⟩
  | succ k ih =>
    rw [show tail (k+1)=lit 24 1++tail k from rfl,List.length_append,ih.1,
      show (lit 24 1).length=24 from rfl,Nat.add_comm k 1,group_add]
    exact ⟨by omega,(check 0 (lit 24 1) (by decide +kernel)).join ih.2⟩

theorem emit (d : Nat) (u v : Bits) (b : Bool) :
    Sweep 0 (raw d u v b) 0 (train (amount u v) (2^d) b) := by
  have h : Sweep 0 (token (mode b)) 0 (token (mode b)) := by
    cases b <;> exact check 0 (token (mode _)) (by decide +kernel)
  rw [raw,body,List.append_assoc]
  exact (write_units (loose u v)).2.join ((write_clock (2^d)).2.join h)

variable {d : Nat} {u v : Bits}

def Fits (d : Nat) (u v : Bits) := u.length=width d ∧ v.length=width d

theorem length (h : Fits d u v) (b : Bool) : (raw d u v b).length=size d := by
  rw [raw,body,List.length_append,List.length_append,mode_size,(write_units _).1,
    (write_clock _).1,loose,List.length_cons,List.length_append,List.length_map,h.1,h.2,size]
  omega

theorem first (h : Fits d u v) (b : Bool) :
    Walk (CTS.initial program (raw d u v b)) (size d) (stage (amount u v) (2^d) b) := by
  rw [←length h b]
  exact (emit d u v b).pass

theorem totals (h : Fits d u v) :
    0<amount u v ∧ amount u v<2*3^d ∧
    (amount u v=3^d ↔ u.count true=v.count true) := by
  have a : (v.map (!·)).count true+v.count true=v.length := by
    clear h
    induction v with
    | nil => rfl
    | cons b v ih =>
      cases b <;> simp_all <;> omega
  have c := List.count_le_length (l:=u) (a:=true)
  have e := Nat.pow_pos (show 0<3 by decide) (n:=d)
  rw [amount,loose,List.count_cons_self,List.count_append]
  unfold Fits width at h
  omega

end Rule30.ForwardLoom.Sieve
