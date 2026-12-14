import Rule30.Plan.Packed
import Rule30.Arithmetic

/-!
The algebra of the four right-moving cells under arbitrary boundary
signals. Thirteen bits determine the complete action. A hardware realization
of every action by one fixed timing program is given in ActionTiming.
-/
namespace Rule30.Actions
open Arithmetic Plan.Packed

structure Register where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
deriving DecidableEq, Repr

def parity (p : Bool → Bool → Bool) : Bool :=
  p false false ^^ p true false ^^ p false true ^^ p true true

private theorem parity_xor (p q : Bool → Bool → Bool) :
    parity (fun a b => p a b ^^ q a b) = (parity p ^^ parity q) := by
  simp only [parity,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

private theorem parity_change (p : Bool → Bool → Bool) (u : Bool) (v : Bool → Bool) :
    parity (fun a b => p (a ^^ u) (b ^^ v a)) = parity p := by
  unfold parity
  cases u <;> cases h : v false <;> cases k : v true <;>
    simp [h,k] <;> simp only [Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm]

/-- Control A may be inverted, B toggles by one of four unary functions,
and C toggles by one of sixteen binary functions. For each A the parity
of the four D toggles at that value of A is the parity of the C toggles. -/
structure Table where
  a : Bool
  b : Bool → Bool
  c : Bool → Bool → Bool
  d : Bool → Bool → Bool → Bool
  lawful : ∀ i, parity (d i) = parity c

namespace Table

def apply (t : Table) (x : Register) : Register :=
  ⟨x.a ^^ t.a, x.b ^^ t.b x.a, x.c ^^ t.c x.a x.b, x.d ^^ t.d x.a x.b x.c⟩

def identity : Table :=
  ⟨false,fun _ => false,fun _ _ => false,fun _ _ _ => false,fun _ => rfl⟩

def thenDo (p q : Table) : Table where
  a := p.a ^^ q.a
  b i := p.b i ^^ q.b (i ^^ p.a)
  c i j := p.c i j ^^ q.c (i ^^ p.a) (j ^^ p.b i)
  d i j k := p.d i j k ^^ q.d (i ^^ p.a) (j ^^ p.b i) (k ^^ p.c i j)
  lawful i := by
    rw [parity_xor,parity_xor,parity_change,parity_change,p.lawful,q.lawful]

@[simp] theorem identity_apply (x : Register) : identity.apply x = x := by
  simp [apply,identity]

@[simp] theorem comp (p q : Table) (x : Register) :
    (p.thenDo q).apply x = q.apply (p.apply x) := by
  simp [apply,thenDo,Bool.xor_assoc]

def tick (s : Signal) : Table where
  a := s.1 || s.2
  b i := i || s.1
  c i j := i || j
  d _ j k := j || k
  lawful _ := rfl

def summary : List Signal → Table
  | [] => identity
  | s::w => (tick s).thenDo (summary w)

def top (x : Tape) : Register := ⟨x 0,x 1,x 2,x 3⟩

theorem step (s : Signal) (x : Tape) : top (act s x) = (tick s).apply (top x) := by
  simp [top,act,drive,apply,tick,Bool.or_comm]

theorem summarizes (w : List Signal) (x : Tape) :
    top (scan w x) = (summary w).apply (top x) := by
  induction w generalizing x with
  | nil => simp [scan,summary]
  | cons s w ih =>
    change top (scan w (act s x)) = _
    rw [ih,step,summary,comp]

end Table

def lane (j : Nat) : Register := ⟨j.testBit 0,j.testBit 1,j.testBit 2,j.testBit 3⟩

def probe (f : Register → Register) (j : Nat) : Bool :=
  if j = 0 then (f (lane 0)).a
  else if j < 3 then (f (lane (j-1))).b
  else if j < 7 then (f (lane (j-3))).c
  else (f (lane (j-7))).d

def signature (f : Register → Register) : Nat := pack (probe f) 13

theorem bound (f : Register → Register) : signature f < 8192 := pack_lt _ _

private theorem fourth {p q : Bool → Bool → Bool} (h : parity p = parity q)
    (x : p false false = q false false) (y : p true false = q true false)
    (z : p false true = q false true) : p true true = q true true := by
  unfold parity at h
  rwa [x,y,z,Bool.xor_right_inj] at h

theorem unique {p q : Table} (same : signature p.apply = signature q.apply) :
    p.apply = q.apply := by
  have eq (i : Nat) (lt : i < 13) : probe p.apply i = probe q.apply i := by
    have e := congrArg (fun n => Nat.testBit n i) same
    simpa [signature,pack_bit,lt] using e
  have a : p.a = q.a := (Bool.xor_right_inj (x:=false)).mp (eq 0 (by decide))
  have b (i : Bool) : p.b i = q.b i := by
    cases i
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 1 (by decide))
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 2 (by decide))
  have c : p.c = q.c := by
    funext i j
    cases i <;> cases j
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 3 (by decide))
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 5 (by decide))
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 4 (by decide))
    · exact (Bool.xor_right_inj (x:=false)).mp (eq 6 (by decide))
  have d (i j k : Bool) : p.d i j k = q.d i j k := by
    have e : parity (p.d i) = parity (q.d i) := by rw [p.lawful,q.lawful,c]
    have x : p.d i false false = q.d i false false := by
      cases i
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 7 (by decide))
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 8 (by decide))
    have y : p.d i true false = q.d i true false := by
      cases i
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 9 (by decide))
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 10 (by decide))
    have z : p.d i false true = q.d i false true := by
      cases i
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 11 (by decide))
      · exact (Bool.xor_right_inj (x:=false)).mp (eq 12 (by decide))
    cases j <;> cases k
    · exact x
    · exact z
    · exact y
    · exact fourth e x y z
  funext x
  simp [Table.apply,a,b,c,d]


private def makeD (c : Bool → Bool → Bool) (u v w : Bool) : Bool → Bool → Bool
  | false,false => u
  | true,false => v
  | false,true => w
  | true,true => parity c ^^ (u ^^ v ^^ w)

private theorem checkD (c : Bool → Bool → Bool) (u v w : Bool) :
    parity (makeD c u v w) = parity c := by
  change (u ^^ v ^^ w ^^ (parity c ^^ (u ^^ v ^^ w))) = parity c
  simp [Bool.xor_comm,Bool.xor_assoc,Bool.xor_left_comm]

/-- The free bits of a legal table are numbered exactly as in signature. -/
def decode (i : Nat) : Table :=
  let c := fun a b : Bool => i.testBit (3+a.toNat+2*b.toNat)
  ⟨i.testBit 0,fun a => i.testBit (1+a.toNat),c,
    fun a => makeD c (i.testBit (7+a.toNat)) (i.testBit (9+a.toNat)) (i.testBit (11+a.toNat)),
    fun _ => checkD _ _ _ _⟩

theorem encode_decode {i : Nat} (lt : i < 8192) :
    signature (decode i).apply = i := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [signature,pack_bit]
  by_cases h : j < 13
  · simp only [h,decide_true,Bool.true_and]
    have b : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨
        j=10 ∨ j=11 ∨ j=12 := by omega
    rcases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Bool.false_xor _
  have hi : i < 2^j := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide : 0<2)
    (show 13 ≤ j by omega))
  simp [h,Nat.testBit_lt_two_pow hi]

end Rule30.Actions
