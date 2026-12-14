import Rule30.Quad.HiddenClock

/-!
A recurring physical target controlled by arbitrarily many lower-order
counter digits. At every step the upper block is in one of 2^k phases.
A literal target bit is free and the whole payload behind it is free.
At the return of this block the target has been complemented. Thus the
selector for a single step has odd truth-table parity.
-/
namespace Rule30.Quad.Hidden.Control
open HeadContact (Train probe write)
open Ruler (frame add origin front)

def view (e : Train) (i s : Nat) := e.phase (2^i*s)

def target (e : Train) (i k : Nat) := e.ray (i+k)

def sample (e : Train) (i k s : Nat) := view e i s (target e i k)

def select (e : Train) (i k s : Nat) := sample e i k s ^^ sample e i k (s+1)

/-- Only the sites strictly above the target are specified. -/
def Record (e : Train) (i k s : Nat) (x : Row) : Prop :=
  ∀ j>target e i k, x j=view e i s j

def parity (f : Nat → Bool) (s : Nat) : Nat → Bool
  | 0 => false
  | n+1 => parity f s n ^^ f (s+n)

variable {e : Train} {i k s : Nat} {x : Row}

theorem view_add (e : Train) (i s n : Nat) :
    view e i (s+n)=frame (view e i s) (e.spacing i*n) := by
  rw [view,view,Train.phase,Train.phase,Train.spacing,Nat.mul_add,Nat.mul_add,add,Nat.mul_assoc]

theorem view_zero (e : Train) (i : Nat) : view e i 0=e.seed := by
  rw [view,Nat.mul_zero,e.zero]

theorem view_next (e : Train) (i s : Nat) :
    view e i (s+1)=frame (view e i s) (e.spacing i) := by
  rw [view_add,Nat.mul_one]

theorem initial (e : Train) (i k s : Nat) : Record e i k s (view e i s) :=
  fun _ _ => rfl

theorem advance (h : Record e i k s x) (n : Nat) :
    Record e i k (s+n) (frame x (e.spacing i*n)) := by
  intro j hj
  rw [view_add]
  exact Ruler.same (a:=target e i k+1) (fun j b => h j (by omega)) _ _ (by omega)

theorem upper (e : Train) (i k s : Nat) :
    Record e i k s (view e i (s+2^k)) := by
  intro j hj
  rw [Nat.add_comm,view_add,show view e i s=frame e.seed (e.spacing i*s) by
    rw [view,Train.phase,Train.spacing,Nat.mul_assoc]]
  apply Ruler.same (a:=target e i k+1) _ _ _ (by omega)
  intro r hr
  rw [view,←Nat.pow_add]
  simpa only [Nat.mul_one] using e.armed (i+k) 1 r (by unfold target at hr;omega)

theorem lower (e : Train) (i k s : Nat) :
    sample e i k (s+2^k)=(!sample e i k s) := by
  unfold sample view target
  rw [Nat.mul_add,←Nat.pow_add,e.carry]

theorem cycle (e : Train) (i k s : Nat) : select e i k (s+2^k)=select e i k s := by
  unfold select
  rw [show s+2^k+1=s+1+2^k by omega,lower,lower]
  cases sample e i k s <;> cases sample e i k (s+1) <;> rfl

theorem telescope (e : Train) (i k s n : Nat) :
    parity (select e i k) s n=(sample e i k s ^^ sample e i k (s+n)) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity,ih,select]
    exact (show ∀ a b c : Bool, ((a ^^ b) ^^ (b ^^ c))=(a ^^ c) by decide) _ _ _

theorem odd (e : Train) (i k s : Nat) : parity (select e i k) s (2^k)=true := by
  rw [telescope,lower]
  cases sample e i k s <;> rfl

theorem act (h : Record e i k s x) (n : Nat) :
    frame x (e.spacing i*n) (target e i k)=
      (x (target e i k) ^^ parity (select e i k) s n) := by
  let j := target e i k
  rw [telescope,sample,sample,view_add]
  by_cases a : x j=view e i s j
  · have eq : ∀ r≥j, x r=view e i s r := by
      intro r hr
      by_cases b : r=j
      · rwa [b]
      exact h _ (by omega)
    rw [Ruler.same eq _ _ (Int.le_refl _),a]
    simp [j]
  have d : Rightmost x (view e i s) j := ⟨a,h⟩
  have b := (front d (e.spacing i*n)).1
  exact (show ∀ p q a b : Bool, p≠q → a≠b → a=(p ^^ (q ^^ b)) by decide) _ _ _ _ a b

theorem step (h : Record e i k s x) :
    Record e i k (s+1) (frame x (e.spacing i)) ∧
    frame x (e.spacing i) (target e i k)=(x (target e i k) ^^ select e i k s) := by
  have a := advance h 1
  have b := act h 1
  simpa only [Nat.mul_one,parity,Nat.add_zero,Bool.false_xor] using And.intro a b

theorem restore (h : Record e i k s x) :
    Record e i k s (frame x (e.spacing i*2^k)) ∧
    frame x (e.spacing i*2^k) (target e i k)=(!x (target e i k)) := by
  refine ⟨fun j hj => (advance h _ _ hj).trans (upper e i k s j hj),?_⟩
  rw [act h,odd]
  simp

theorem first (h : Record e i k s x) : e.Armed i x := by
  intro j hj
  have le : e.distance i≤e.distance (i+k) := by
    by_cases z : k=0
    · simp [z]
    exact Nat.le_of_lt (e.increasing (by omega))
  rw [h j (by unfold target Train.ray at *;omega)]
  exact e.armed i s j hj

theorem decide_bit (h : Record e i k s x) (pos : 0<k) :
    probe x e.site (e.distance i)=decide (s%2=1) := by
  rw [(first h).read,h (e.ray i) (by
    have := e.increasing (show i<i+k by omega)
    unfold target Train.ray;omega)]
  exact e.value i s

theorem toggles (e : Train) (i s : Nat) :
    select e i 1 (s+1)=(!select e i 1 s) := by
  have a := odd e i 1 s
  change parity _ _ 2=true at a
  rw [parity,parity,parity,Nat.add_zero,Bool.false_xor] at a
  exact (show ∀ a b : Bool, (a ^^ b)=true → b=(!a) by decide) _ _ a

theorem polarity (e : Train) (i s : Nat) :
    select e i 1 s=(select e i 1 0 ^^ decide (s%2=1)) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [toggles,ih]
    by_cases h : s%2=0
    · simp [h,show (s+1)%2=1 by omega]
    simp [show s%2=1 by omega,show (s+1)%2=0 by omega]

/-- One stored decision chooses identity or complement on the next
tap. Its opposite is read back at the following visit. The choice of
polarity is fixed by the seed and address. -/
theorem relay (h : Record e i 1 s x) :
    let y := frame x (e.spacing i)
    Record e i 1 (s+1) y ∧
    y (target e i 1)=(x (target e i 1) ^^ (select e i 1 0 ^^ probe x e.site (e.distance i))) ∧
    probe y e.site (e.distance i)=write x e.site (e.distance i) ∧
    write x e.site (e.distance i)=(!probe x e.site (e.distance i)) := by
  have r := step h
  have g := (first h).cycle
  refine ⟨r.1,?_,g.2⟩
  dsimp only
  rw [r.2,polarity,decide_bit h (by decide)]

end Rule30.Quad.Hidden.Control
