import Rule30.GridRevisitMajorityHigherCross

/-!
The first changed ray of the dyadic memory gives any selected high digit on a divisible count. One further ray stores a freely assigned bit. Its value at contact includes a correction of period four.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Higher.Lever
open Field.Crystal

def index (k : Nat) := Dial.pin source k
def Blank (s : Tape) (k : Nat) := ∀ j≤index k,s j=false
def power (k a : Nat) := 2^k*a
def correction (k a : Nat) := Dial.cell source (power k (a%4)) (index k+1)
def stored (k a : Nat) (v : Bool) := correction k a ^^ v

variable {x s : Tape} {n k j a : Nat}

theorem room (k : Nat) : k≤index k ∧ index k<96*2^k := by
  constructor
  · induction k with
    | zero => omega
    | succ k ih => exact Nat.lt_of_le_of_lt ih (Dial.inc source k)
  have l := Dial.bound source k
  rw [Dial.edge,show source.word.length=48 by rfl] at l
  have : 0<2^k := Nat.pow_pos (by decide)
  unfold index
  omega

theorem quiet (k a : Nat) (e : j<index k) : Dial.cell source (power k a) j=false := by
  rw [Dial.reduce source k _ _ e,power,Nat.mul_mod_right]
  rfl

theorem digit (k a : Nat) : Dial.cell source (power k a) (index k)=odd a := by
  induction a with
  | zero => rw [power,Nat.mul_zero];rfl
  | succ a ih =>
    rw [show power k (a+1)=power k a+2^k by rw [power,power,Nat.mul_succ],
      show Dial.cell source (power k a+2^k) (index k)=
        (!Dial.cell source (power k a) (index k)) from Dial.flip _ _ _,ih]
    cases h : odd a <;> simp [odd] at h ⊢ <;> omega

theorem cycle (k a : Nat) : Dial.cell source (power k a) (index k+1)=correction k a := by
  have l : index k+1<Dial.pin source (k+2) :=
    Nat.lt_of_le_of_lt (Dial.inc source k) (Dial.inc source (k+1))
  rw [Dial.reduce source (k+2) _ _ l,
    show power k a%2^(k+2)=power k (a%4) by
      rw [power,power,Nat.pow_add,Nat.mul_mod_mul_left]]
  rfl

theorem digits (h : Blank s k) (a : Nat) :
    (∀ j<index k,Dial.applyAt source (power k a) s j=false) ∧
    Dial.applyAt source (power k a) s (index k)=odd a ∧
    Dial.applyAt source (power k a) s (index k+1)=stored k a (s (index k+1)) := by
  have e : ∀j<index k+1,s j=empty j := fun _ hj => h _ (by omega)
  have u := fillLocalMany e (Dial.route source (power k a))
  have m := Machine.Fixed.delta (Dial.route source (power k a)) e
  change (Dial.applyAt source (power k a) s (index k+1) ^^
    Dial.cell source (power k a) (index k+1))=(s (index k+1) ^^ false) at m
  rw [cycle] at m
  exact ⟨fun j hj => (u j (by omega)).trans (quiet k a hj),
    (u _ (by omega)).trans (digit k a),
    (by decide : ∀x y z : Bool,(x ^^ y)=(z ^^ false) → x=(y ^^ z)) _ _ _ m⟩

def register (k : Nat) (v : Bool) (s : Tape) : Tape :=
  Rec.concat empty (index k+1) (Rec.concat (fun _ => v) 1 s)

theorem set (k : Nat) (v : Bool) (s : Tape) :
    Blank (register k v s) k ∧ register k v s (index k+1)=v ∧
    drop (register k v s) (index k+1+1)=s := by
  refine ⟨fun j hj => if_pos (by omega),?_,?_⟩
  · simp [register,Rec.concat]
  · funext j
    simp [register,Rec.concat,drop,show ¬index k+1+1+j<index k+1 by omega,
      show index k+1+1+j-(index k+1)=1+j by omega,show ¬1+j<1 by omega,show 1+j-1=j by omega]

end Higher.Lever

end Rule30.Grid.Revisit.Majority
