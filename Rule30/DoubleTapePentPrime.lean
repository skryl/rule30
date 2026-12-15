import Rule30.DoubleTapePentFrontTrain
import Rule30.TwoFiveAddWord

/-!
Mutually inverse low-bit-first arithmetic. The pair carried by a packet
consists of the previous source digit of a triple and an ordinary carry.
In division mode the source digit is the just-written quotient digit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
open Two.Feedback
set_option Elab.async false

abbrev Reg := Bool × Bool
abbrev Word := List Bool

def empty : Reg := (false,false)
def index (q : Reg) := q.1.toNat + 2*q.2.toNat
def packet (q : Reg) : State := [2,4,3,0][index q]!
def weight (q : Reg) := q.1.toNat+q.2.toNat
def digit (x : Bool) (q : Reg) := x ^^ q.1 ^^ q.2
def update (d w : Bool) (q : Reg) : Reg :=
  let z := if d then w else digit w q
  (z,(q.1 && q.2) || (z && (q.1 || q.2)))
def next (d x : Bool) (q : Reg) := update d (digit x q) q

def result (d : Bool) : Word → Reg → Word
  | [],_ => []
  | x::xs,q => digit x q::result d xs (next d x q)

def finish (d : Bool) : Word → Reg → Reg
  | [],q => q
  | x::xs,q => finish d xs (next d x q)

def bits : Nat → Nat → Word
  | 0,_ => []
  | n+1,x => decide (x%2=1)::bits n (x/2)

abbrev val (xs : Word) := Five.PairLatch.value xs

theorem step (d x : Bool) (q : Reg) :
    (!x ^^ Front.active (packet q))=digit x q ∧
    digit (!x) q=(!digit x q) ∧
    digit (digit x q) q=x ∧
    (next d x q).1=(if d then digit x q else x) ∧
    next (!d) (digit x q) q=next d x q ∧
    (digit x q).toNat+2*weight (next false x q)=3*x.toNat+weight q ∧
    3*(digit x q).toNat+weight q=x.toNat+2*weight (next true x q) := by
  rcases q with ⟨a,b⟩
  decide +revert +kernel

theorem restore (d : Bool) (xs : Word) (q : Reg) :
    result (!d) (result d xs q) q=xs ∧ finish (!d) (result d xs q) q=finish d xs q := by
  induction xs generalizing q with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨_,_,e,_,f,_⟩ := step d x q
    obtain ⟨h,k⟩ := ih (next d x q)
    rw [result,result,finish,finish,e,f,h,k]
    exact ⟨rfl,rfl⟩

theorem length (d : Bool) (xs : Word) (q : Reg) :
    (result d xs q).length=xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [result,List.length_cons,List.length_cons,ih]

theorem finish_append (d : Bool) (xs ys : Word) (q : Reg) :
    finish d (xs++ys) q=finish d ys (finish d xs q) := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,finish,finish,ih]

theorem triple (xs : Word) (q : Reg) :
    val (result false xs q)+2^xs.length*weight (finish false xs q)=3*val xs+weight q := by
  induction xs generalizing q with
  | nil => simp [result,finish,val,Five.PairLatch.value]
  | cons x xs ih =>
    have e := (step false x q).2.2.2.2.2.1
    have h := ih (next false x q)
    unfold val at h ⊢
    rw [result,finish,Five.PairLatch.value,Five.PairLatch.value,List.length_cons,Nat.pow_succ,
      Nat.mul_right_comm (2^xs.length) 2 (weight _)]
    omega

theorem third (xs : Word) (q : Reg) :
    3*val (result true xs q)+weight q=val xs+2^xs.length*weight (finish true xs q) := by
  have h := triple (result true xs q) q
  have a : result false (result true xs q) q=xs := (restore true xs q).1
  have b : finish false (result true xs q) q=finish true xs q := (restore true xs q).2
  rw [a,b,length] at h
  exact h.symm

theorem zero (q : Reg) : weight q=0 ↔ q=empty := by
  rcases q with ⟨a,b⟩
  decide +revert +kernel

private theorem cancel (n k : Nat) (h : 3∣2^n*k) : 3∣k := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at h
    apply ih
    omega

theorem divides (xs : Word) : finish true xs empty=empty ↔ 3∣val xs := by
  have e := third xs empty
  rw [show weight empty=0 by rfl] at e
  constructor
  · intro a
    rw [a,show weight empty=0 by rfl,Nat.mul_zero] at e
    omega
  intro h
  have c := cancel xs.length (weight (finish true xs empty)) (by omega)
  have k : ∀ q : Reg, weight q≤2 := by
    intro q;rcases q with ⟨a,b⟩;decide +revert
  have := k (finish true xs empty)
  rw [←zero]
  omega

theorem exact_third (xs : Word) (h : 3∣val xs) :
    val (result true xs empty)=val xs/3 := by
  have e := third xs empty
  rw [(divides xs).mpr h,show weight empty=0 by rfl,Nat.mul_zero] at e
  omega

theorem multiply (xs : Word) :
    val (result false xs empty)=3*val xs%2^xs.length ∧
    (finish false xs empty=empty ↔ 3*val xs<2^xs.length) := by
  have e := triple xs empty
  rw [show weight empty=0 by rfl,Nat.add_zero] at e
  have a := Five.PairLatch.bound (result false xs empty)
  rw [length] at a
  constructor
  · rw [←e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
  rw [←zero,←e]
  constructor
  · intro h
    rw [h,Nat.mul_zero,Nat.add_zero];exact a
  intro h
  apply Classical.byContradiction
  intro hn
  have b := Nat.mul_le_mul_left (2^xs.length)
    (show 1≤weight (finish false xs empty) by omega)
  rw [Nat.mul_one] at b
  omega

theorem size (n x : Nat) : (bits n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [bits,List.length_cons,ih]

theorem read_bits (n x : Nat) (h : x<2^n) : val (bits n x)=x := by
  induction n generalizing x with
  | zero => change 0=x;rw [Nat.pow_zero] at h;omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have a := ih (x/2) (by omega)
    unfold val at a ⊢
    rw [bits,Five.PairLatch.value,a]
    by_cases t : x%2=1 <;> simp [t] <;> omega

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Prime
