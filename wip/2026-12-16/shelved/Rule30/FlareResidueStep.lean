import Rule30.FlareResidueDigits

namespace Rule30.TagResidue

/-! A pop costs two terms. The old tail cancels. Its contents need
not be examined by a reader scheduling the next command. -/
variable {p : CTS.Program} {s y : State p} {q r : Fin p.size} {xs ys : Tape p}
variable {i j k t n : Nat}

def tag (q : Fin p.size) (empty : Bool) :=
  (if empty then 1 else 3) + 4*(q.val+base p)
def size (s : State p) := tag s.write s.ones.isEmpty + 4*base p*digits s.ones
def age (k : Nat) (s : State p) := base p^k*size s

theorem unpack (s : State p) :
    size s=(if s.ones.isEmpty then 1 else 3)+
      4*(s.write.val+base p*(1+digits s.ones)) := by
  simp only [size,tag,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc]
  omega

theorem unique (e : size s=size y) : s=y := by
  rw [unpack,unpack] at e
  have a : s.write.val+base p*(1+digits s.ones)=y.write.val+base p*(1+digits y.ones) := by
    split at e <;> split at e <;> omega
  have h := splitDigit a
  have b := uniqueDigits s.ones y.ones (Nat.add_left_cancel h.2)
  cases s;cases y
  simp only [State.mk.injEq]
  exact ⟨h.1,b⟩

/-- The present write position, first residue and a last-item bit
suffice to determine the low part of a step. -/
def used (q r : Fin p.size) := tag q false+4*base p*r.val
def low (q r : Fin p.size) (last : Bool) :=
  let a := push q r
  base p*tag a.write (last && a.ones.isEmpty) - used q r


theorem used_lt (q r z : Fin p.size) (e : Bool) :
    used q r < base p*tag z e := by
  have a := slot q
  have b := Nat.mul_le_mul_left (4*base p) (slot r)
  have c : 1+4*base p≤tag z e := by unfold tag;split <;> omega
  have d := Nat.mul_le_mul_left (base p) c
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm (base p) 4] at d
  rw [Nat.mul_add] at b
  unfold tag at d
  simp only [used,tag,Bool.false_eq_true,↓reduceIte]
  omega

theorem cost (q r : Fin p.size) (last : Bool) :
    used q r+low q r last =
      base p*tag (push q r).write (last && (push q r).ones.isEmpty) :=
  Nat.add_sub_of_le (Nat.le_of_lt (used_lt ..))

theorem positive (q r : Fin p.size) (last : Bool) : 0<low q r last :=
  Nat.sub_pos_of_lt (used_lt ..)

def delay (q r : Fin p.size) (last : Bool) (i j : Nat) :=
  base p^i * low q r last + 4*base p^(j+1)*extra (push q r).ones

theorem later (q r : Fin p.size) (last : Bool) (i j : Nat) :
    0<delay q r last i j := by
  have := Nat.mul_pos (n:=base p^i) (Nat.pow_pos (by have := big p;omega))
    (positive q r last)
  unfold delay
  omega

theorem readSize (q r : Fin p.size) (xs : Tape p) :
    size ⟨q,r::xs⟩=used q r + 4*base p*base p*digits xs := by
  change tag q false + _=_
  rw [used,digits,Nat.mul_add,←Nat.mul_assoc,Nat.add_assoc]


theorem single (q r : Fin p.size) (xs : Tape p) :
    base p*size (pop ⟨q,r::xs⟩)=
      size ⟨q,r::xs⟩+low q r xs.isEmpty +
      4*base p^(xs.length+2)*extra (push q r).ones := by
  rw [readSize]
  change base p*(tag (push q r).write (xs++(push q r).ones).isEmpty+
    4*base p*digits (xs++(push q r).ones))=_
  have e (a b : Tape p) : (a++b).isEmpty=(a.isEmpty && b.isEmpty) := by cases a <;> rfl
  rw [e,extend,Nat.mul_add,←cost,Nat.mul_add (4*base p),
    Nat.mul_add (base p) (4*base p*digits xs),Nat.pow_succ,Nat.pow_succ]
  ac_rfl

theorem addDelay (i : Nat) (q r : Fin p.size) (xs : Tape p) :
    age i ⟨q,r::xs⟩+delay q r xs.isEmpty i (i+xs.length+1)=age (i+1) (pop ⟨q,r::xs⟩) := by
  rw [age,age,delay,Nat.pow_succ (base p) i,Nat.mul_assoc (base p^i),single,
    Nat.mul_add (base p^i),Nat.mul_add (base p^i),←Nat.add_assoc]
  congr 1
  rw [show i+xs.length+1+1=i+(xs.length+2) by omega,Nat.pow_add]
  ac_rfl


end Rule30.TagResidue
