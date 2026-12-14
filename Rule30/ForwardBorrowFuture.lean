import Rule30.ForwardBorrowBranch

/-!
A single intermediate comparison can be followed for arbitrarily
many more arithmetic operations. After the chosen report interval
the operation dates are the ordinary first-write dates shifted by
one prefix period. Nothing is changed on either trajectory.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select toggle)

def depth (n : Nat) := 2^(width n-2)
def edit (h : Pair) (p : Script) (i : Nat) (r : Pair) :=
  write (stage (seed h p) (i+1)) (port i) r
def prime (h : Pair) (p : Script) (n : Nat) := stage (seed h p) (depth n)
def variant (h : Pair) (p : Script) (n i : Nat) (r : Pair) :=
  stage (edit h p i r) (depth n-(i+1))
def atCut (n i : Nat) := stamp n i+2
def afterCut (n i k : Nat) := finish n+firstDate 0 (i+1+k)
def lane (x : Tape) (n i k : Nat) :=
  read (atTime x (afterCut n i (k+1))) (port (i+1+k))

theorem depth_eq (n : Nat) : 4*depth n=finish n := by
  have t := Nat.pow_add 2 (width n-2) 2
  rw [Nat.sub_add_cancel (by unfold width Storage.width Storage.base;omega)] at t
  rw [depth,Nat.mul_comm]
  exact t.symm

variable {n i j k : Nat} (h : Pair) (p : Script)

theorem cut (a : i≤n) : atCut n i+4*(i+1)=finish n := by
  have := window a
  unfold atCut;omega

theorem ready_edit (i : Nat) (r : Pair) :
    Ready (edit h p i r) p (i+1) (control (address h p i) (p i) r) := by
  rw [edit,next]
  exact (active h p i).again r

theorem normal (i : Nat) : edit h p i (middle (address h p i) (p i))=stage (seed h p) (i+1) := by
  rw [edit,next,← (active h p i).packet.middle_data,unchanged]

theorem preparation (n t : Nat) (a : j<width n) :
    atTime (prime h p n) t j=atTime (seed h p) t j := by
  rw [run_eq,run_eq,prime,stage,depth_eq,finish]
  refine local_steps _ _ (fun l _ _ => ?_)
  have u := Bank.pass_period (seed h p) (width n) 0 l (by omega)
  rw [Nat.zero_add] at u
  exact u

theorem primed (a : i≤n) :
    variant h p n i (middle (address h p i) (p i))=prime h p n := by
  have b := cut a
  rw [← depth_eq] at b
  rw [variant,normal,stage,stage,prime,stage,← passes_add,
    show 4*(i+1)+4*(depth n-(i+1))=4*depth n by omega]

theorem at_variant (a : i≤n) (r : Pair) :
    atTime (variant h p n i r) (atCut n i)=edit h p i r := by
  have b := cut a
  rw [← depth_eq] at b
  rw [run_eq,variant,stage,show 4*(depth n-(i+1))=atCut n i by omega,cancel]

theorem at_prime (a : i≤n) :
    atTime (prime h p n) (atCut n i)=stage (seed h p) (i+1) := by
  rw [← primed h p a,at_variant _ _ a,normal]

theorem substitution (a : i≤n) (r : Pair) :
    atTime (variant h p n i r) (atCut n i)=
      write (atTime (prime h p n) (atCut n i)) (port i) r := by
  rw [at_variant _ _ a,at_prime _ _ a];rfl

theorem future_time (a : i≤n) (k : Nat) :
    afterCut n i k=atCut n i+date (width (0+3*(i+1+k)+1)) (4*k+2) := by
  have u := cut a
  have v := window (show i+1+k≤0+3*(i+1+k)+1 by omega)
  rw [afterCut,firstDate,date]
  unfold finish at *
  omega

theorem rising (n i k : Nat) : afterCut n i k<afterCut n i (k+1) := by
  have t := times 0 (i+1+k)
  have q := (times 0 (i+1+k+1)).1
  rw [afterCut,afterCut,← Nat.add_assoc (i+1) k 1]
  omega

theorem future (a : i≤n) (r : Pair) (k : Nat) (c : j<port (i+1+k)+54) :
    atTime (variant h p n i r) (afterCut n i k) j=passes (stage (edit h p i r) k) 2 j := by
  rw [future_time a,← following,at_variant _ _ a,stage,← passes_add]
  exact observe _ _ _ _ (by unfold width Storage.width Storage.base;omega)
    (Nat.lt_of_lt_of_le c (room (by omega)))

theorem reach (a : i≤n) (r : Pair) (k : Nat) :
    First (atTime (variant h p n i r) (afterCut n i k)) (i+1+k)
      (route p (i+1) (control (address h p i) (p i) r) k) (p (i+1+k)) :=
  ((ready_edit h p i r).advance k).first.agree (fun _ c => future h p a r k c)

theorem answer (a : i≤n) (r : Pair) (k : Nat) :
    lane (variant h p n i r) n i k=
      update (route p (i+1) (control (address h p i) (p i) r) k) (p (i+1+k)) := by
  refine (read_eq ?_).trans (((ready_edit h p i r).advance k).output.data)
  intro j c
  have q := future h p a r (k+1) (j:=j) (by unfold port base at *;omega)
  rw [next] at q
  exact q

theorem handoff (a : i≤n) (r : Pair) :
    let x := atTime (variant h p n i r) (afterCut n i 0)
    Repeat x (port i) (address h p i) (p i) r ∧
    First x (i+1) (control (address h p i) (p i) r) (p (i+1)) := by
  refine ⟨((active h p i).packet.again r).1.agree ?_,reach h p a r 0⟩
  intro j t
  have f := future h p a r 0 (j:=j) (by unfold port base at *;omega)
  rw [edit,next] at f
  exact f

theorem relay (a : ∀ j≥i,p j=Storage.blank) (s : Bool) (k : Nat) :
    route p i s k=s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [route,ih,a _ (by omega)];cases s <;> rfl

/-- On the automatic continuation the high bit alone causes a
difference in every future update. -/
theorem every_write (a : i≤n) (b : (p i).b=false) (c : ∀ j≥i+1,p j=Storage.blank)
    (r u : Pair) (k : Nat) :
    lane (variant h p n i r) n i k=lane (variant h p n i u) n i k ↔ r.b=u.b := by
  rw [answer h p a,answer h p a,relay p c,relay p c,from_high _ _ _ b,from_high _ _ _ b,
    c _ (by omega)]
  rcases r with ⟨d,e⟩
  rcases u with ⟨f,g⟩
  cases address h p i <;> cases e <;> cases g <;> simp [toggle,update,Storage.blank]

end Rule30.Twin.Dual.Borrow
