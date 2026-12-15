import Rule30.WatchHeadBeaconGrowth
import Rule30.Plan.Pass

/-!
Compile an arbitrary marked cyclic tag table into one cyclic
track of bits. The only possible appendants are empty, a block
of zeros, and a block of ones. A separate substep tests the mark.
-/
namespace Rule30.HeadRelay
open Rotor.Front.Pair.Compass.Pulse (Word)
open Plan (Target Slot)

def size (p : Target) := 4*p.width
def length (p : Target) := size p*p.prog.size
def phase (p : Target) (i : Nat) : p.Phase := ⟨i%p.prog.size,Nat.mod_lt _ p.prog.positive⟩
def address (p : Target) (j : Nat) := phase p (j/size p)

def token (n : Nat) (b : Bool) := List.replicate n b
def encode (n : Nat) (w : Word) := w.flatMap (token n)

def piece (m : Bool) (s : Slot) : Word :=
  [m,decide (s=some false),decide (s=some true),false]

def lines (m : Bool) (v : List Slot) := v.flatMap (piece m)
def control (p : Target) (q : p.Phase) :=
  lines (decide (q=p.mark)) (Plan.pack p.width (p.prog.rules q))

def bit (p : Target) (j : Nat) :=
  ((control p (address p j))[j%size p]?).getD false

def effect (n : Nat) (b : Bool) (j : Nat) :=
  if b then if j%4=1 then token n false else if j%4=2 then token n true else []
  else []

def emit (p : Target) (j : Nat) (b : Bool) :=
  if b then effect (size p) (bit p j) j else []

theorem enough (p : Target) : 8≤size p := by
  have := p.expands
  unfold size;omega

theorem positive (p : Target) : 0<size p := by have := enough p;omega
theorem live (p : Target) : 0<length p := Nat.mul_pos (positive p) p.prog.positive

theorem four (p : Target) (j : Nat) : (size p*j)%4=0 := by
  rw [size,Nat.mul_assoc];omega

theorem lengthToken (n : Nat) (b : Bool) : (token n b).length=n := by simp [token]
theorem lengthCode (n : Nat) (w : Word) : (encode n w).length=n*w.length := by
  induction w with
  | nil => simp [encode]
  | cons b w ih =>
    rw [show encode n (b::w)=token n b++encode n w by simp [encode],
      List.length_append,lengthToken,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem join (n : Nat) (u v : Word) : encode n (u++v)=encode n u++encode n v :=
  List.flatMap_append

theorem head (n : Nat) (h : 0<n) (w : Word) : (encode n w).head?=w.head? := by
  cases w with
  | nil => rfl
  | cons b w =>
    cases n with
    | zero => omega
    | succ n => simp [encode,token,List.replicate_succ]

theorem lineSize (m : Bool) (v : List Slot) : (lines m v).length=4*v.length := by
  induction v with
  | nil => simp [lines]
  | cons a v ih =>
    rw [show lines m (a::v)=piece m a++lines m v by simp [lines],List.length_append,
      show (piece m a).length=4 from rfl,ih,List.length_cons];omega

theorem full (p : Target) (q : p.Phase) : (control p q).length=size p := by
  rw [control,lineSize,Plan.pack_length (p.fits q)];rfl

theorem addressAt (p : Target) (i j : Nat) (a : j<size p) :
    address p (size p*i+j)=phase p i := by
  rw [address,Nat.add_comm,Nat.add_mul_div_left _ _ (positive p),Nat.div_eq_of_lt a,Nat.zero_add]

theorem element (p : Target) (i j : Nat) (a : j<size p) :
    bit p (size p*i+j)=(control p (phase p i))[j]'(by rw [full];exact a) := by
  rw [bit,addressAt p i j a,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,
    List.getElem?_eq_getElem (by rw [full];exact a)]
  rfl

theorem period (p : Target) (j : Nat) : bit p (j+length p)=bit p j := by
  have e : address p (j+length p)=address p j := by
    rw [address,address,length,Nat.add_mul_div_left _ _ (positive p)]
    apply Fin.ext
    simp [phase]
  rw [bit,e,length,Nat.add_mul_mod_self_left];rfl

theorem residue (p : Target) (j : Nat) : bit p (j%length p)=bit p j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : j<length p
    · rw [Nat.mod_eq_of_lt h]
    have l := live p
    have e := ih (j-length p) (by omega)
    conv => rhs; rw [←Nat.sub_add_cancel (Nat.le_of_not_lt h),period]
    rw [←e,←Nat.add_mod_right (j-length p) (length p),Nat.sub_add_cancel (Nat.le_of_not_lt h)]

end Rule30.HeadRelay
