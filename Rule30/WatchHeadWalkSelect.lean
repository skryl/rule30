import Rule30.WatchHeadWalkSeed

/-!
A scan supplies the slot and one of two instruction types. The
chosen bank for the even type is a single physical cell up to a
fixed polarity. Another cell distinguishes two signs. No complete
count or numerical phase is needed to interpret the instruction.
-/
namespace Rule30.HeadWalk
open HeadContact (Train Stops)
open HeadRates (shift)

def ref (k d : Nat) := train.phase (2^(2*k)*d) (train.ray (2*k+2))
def mode : Layout := fun k => ref k 1 ^^ ref k 3

def tag (x : Row) (k : Nat) := x (train.ray (2*k+2))

def phaseBit (x : Row) (k : Nat) :=
  x (train.ray (2*k+1)) ^^ train.phase (2^(2*k)) (train.ray (2*k+1))

def wire (x : Row) (k : Nat) := tag x k ^^ ref k 3

def bank (x : Row) (k : Nat) (odd : Bool) :=
  (if odd then mode k else wire x k) ^^ owner k

def gain (x : Row) (k : Nat) (odd : Bool) :=
  if odd then (tag x k ^^ ref k 2) && mode k
  else if phaseBit x k then !wire x k
  else !((tag x k ^^ ref k 1) && mode k)

variable {x : Row} {n k q t : Nat}

theorem lifted (e : Train) (j z u : Nat) :
    e.phase (z+2^j*u) (e.ray j)=(e.phase z (e.ray j) ^^ decide (u%2=1)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,e.carry,ih]
    by_cases a : u%2=1
    · simp [a,show (u+1)%2=0 by omega]
    simp [show u%2=0 by omega,show (u+1)%2=1 by omega]

theorem sample (k d u : Nat) :
    tag (train.phase (2^(2*k)*(4*u+d))) k=(ref k d ^^ decide (u%2=1)) := by
  have b : 2^(2*k)*(4*u+d)=2^(2*k)*d+2^(2*k+2)*u := by
    rw [Nat.mul_add,Nat.add_comm,Nat.pow_add,←Nat.mul_assoc]
  rw [tag,b,lifted,ref]

theorem phase (k u : Nat) :
    phaseBit (train.phase (2^(2*k)*(2*u+1))) k=decide (u%2=1) := by
  have b : 2^(2*k)*(2*u+1)=2^(2*k)+2^(2*k+1)*u := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm,Nat.pow_succ,Nat.mul_assoc]
  rw [phaseBit,b,lifted]
  exact (show ∀ a b : Bool,((a ^^ b) ^^ a)=b by decide) _ _

theorem choose (e : n+1=2^(2*k)*(q+1)) (a : q%4<3) :
    bank (source n) k (decide (q%4=1))=lane mode k q ∧
    gain (source n) k (decide (q%4=1))=raise (mode k) q := by
  let u := q/4
  have h : upper q=decide (u%2=1) := by
    rw [upper,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    unfold u;omega
  unfold bank gain lane wire pick raise source
  rw [e,h]
  rcases (show q%4=0 ∨ q%4=1 ∨ q%4=2 by omega) with z|z|z
  · have d : q+1=4*u+1 := by unfold u;omega
    have b : phaseBit (train.phase (2^(2*k)*(4*u+1))) k=false := by
      rw [show 4*u+1=2*(2*u)+1 by omega,phase,decide_eq_false (by omega)]
    rw [z,d,b,sample,mode]
    cases ref k 1 <;> cases ref k 3 <;> cases decide (u%2=1) <;> cases owner k <;> simp
  · rw [z,show q+1=4*u+2 by unfold u;omega,sample]
    rw [show ∀ a b : Bool, ((a ^^ b) ^^ a)=b by decide]
    simp
  have d : q+1=4*u+3 := by unfold u;omega
  have b : phaseBit (train.phase (2^(2*k)*(4*u+3))) k=true := by
    rw [show 4*u+3=2*(2*u+1)+1 by omega,phase,decide_eq_true (by omega)]
  rw [z,d,b,sample,show ∀ a b : Bool, ((a ^^ b) ^^ a)=b by decide]
  simp

theorem contact (e : n+1=2^(2*k)*(q+1)) (a : q%4<3) :
    Stops (source n) train.site (train.distance (2*k+(decide (q%4=1)).toNat)) := by
  rw [source,e]
  by_cases b : q%4=1
  · rw [decide_eq_true b,Bool.toNat_true,show q+1=2*(2*(q/4)+1) by omega,
      ←Nat.mul_assoc,←Nat.pow_succ]
    exact train.stop _ _
  rw [decide_eq_false b,Bool.toNat_false,Nat.add_zero,
    show q+1=2*(q/2)+1 by omega]
  exact train.stop _ _

theorem Machine.select (h : Machine x t n) :
    ∃ k odd, Stops (shift x t) 0 (train.distance (2*k+Bool.toNat odd)) ∧
      Change mode n k (bank (shift x t) k odd) (gain (shift x t) k odd) := by
  obtain ⟨k,q,e,a⟩ := locate n
  obtain ⟨p,v⟩ := choose e a
  rw [h.row]
  refine ⟨k,_,contact e a,?_⟩
  rw [p,v]
  exact revise mode e a

end Rule30.HeadWalk
