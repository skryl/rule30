import Rule30.RingReleaseReturn

/-!
Select an earlier register at a later opening. A one-site diagnostic
at its own pin changes a prefix of registers. Changing its two boundary
pins changes just that register, now and on every subsequent visit.
There is no autonomous request signal in this theorem.
-/
namespace Rule30.RingRelease
open RingScan
set_option Elab.async false
set_option maxHeartbeats 1400000

def point (n k j : Nat) : Int := ↑(opening n k)-↑(pin n j)
def complement (f : Program) (j : Nat) := inject f j (!(f j).z)
def choose (f : Program) (j : Nat) :=
  if j=0 then complement f 0 else complement (complement f j) (j-1)
def edit (n k j : Nat) (x : Row) : Row := fun i => if i=point n k j then !x i else x i
def patchAt (n k j : Nat) (x : Row) : Row :=
  if j=0 then edit n k 0 x else edit n k (j-1) (edit n k j x)
def test (f : Program) (n k j : Nat) := patchAt n k j (run (start f n) (opening n k))

variable {n k l i j : Nat}

theorem distance (b : j+1<n) : pin n (j+1)<pin n j := by
  have a := longer (show j+1+1≤n from b)
  unfold pin port
  rw [extent (j+1),width] at a ⊢
  omega

theorem sites (f : Program) (a : j≤k) (u : k<n) (p : Int) :
    test f n k j p≠run (start f n) (opening n k) p ↔
      p=point n k j ∨ (0<j ∧ p=point n k (j-1)) := by
  by_cases d : j=0
  · subst j;by_cases e : p=point n k 0 <;> simp [test,patchAt,edit,e]
  have z : 0<j := by omega
  have h := distance (n:=n) (j:=j-1) (by omega)
  rw [Nat.sub_add_cancel z] at h
  have r : point n k (j-1)≠point n k j := by unfold point;omega
  by_cases e : p=point n k (j-1)
  · subst p;simp [test,patchAt,edit,d,r,z]
  by_cases y : p=point n k j <;> simp [test,patchAt,edit,e,y,d,z,Ne.symm r]

theorem hit (f : Program) (a : j≤k) (u : k<n)
    (p : Int) (l : ↑(opening n k)-↑(size n)<p) :
    edit n k j (run (start f n) (opening n k)) p=
      run (start (complement f j) n) (opening n k) p := by
  by_cases b : ↑(opening n k)<p
  · rw [edit,if_neg (by unfold point;omega),east _ _ _ _ b,east _ _ _ _ b]
  let r := (↑(opening n k)-p).toNat
  have m : r<size n := by unfold r;omega
  rw [show p=↑(opening n k)-↑r by unfold r;omega,edit,complement,point,opening_eq _ u _ m,
     opening_eq _ u _ m,late _ a u _ _ m]
  by_cases e : r=pin n j
  · rw [if_pos (by omega),if_pos e,←opening_eq f u r m,e,restored _ a u]
  rw [if_neg (by omega),if_neg e]

theorem handoff (f : Program) (a : j≤k) (u : k<n)
    (p : Int) (h : ↑(opening n k)-↑(size n)<p) :
    test f n k j p=run (start (choose f j) n) (opening n k) p := by
  rw [test,patchAt,choose]
  split
  · exact hit _ (by omega) u p h
  rw [←hit (complement f j) (j:=j-1) (by omega) u p h,edit,hit _ a u p h]
  rfl

theorem parity (f : Program) (h : j≤l) (i : Nat) :
    value (choose f j) i (l+1)=(value f i (l+1) ^^ decide (i=j)) := by
  rw [choose]
  split
  next e =>
    subst j
    rw [complement,redirect _ h]
    simp
  next e =>
    rw [complement,redirect _ (by omega : j-1≤l),complement,redirect _ h]
    by_cases b : i≤j-1
    · rw [decide_eq_true b,decide_eq_true (by omega),decide_eq_false (by omega)];simp
    rw [decide_eq_false b,decide_eq_decide.mpr (by omega : i≤j ↔ i=j),Bool.xor_false]

theorem addressed (f : Program) (a : j≤k) (b : k≤l) (r : l<n) (s : i≤l) :
    run (test f n k j) (clock n l-opening n k) (site n l i)=
      (bit (start f n) n l i ^^ decide (i=j)) := by
  have e := precedes b r
  have d := target_lt (show i<n by omega)
  rw [cone (handoff f a (by omega : k<n)) _ _ (by unfold site;omega),←run_add,
      Nat.add_sub_of_le (Nat.le_of_lt e),raw _ s r,←parity _ (Nat.le_trans a b)]
  exact raw _ s r

end Rule30.RingRelease
