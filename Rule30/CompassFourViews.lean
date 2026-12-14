import Rule30.CompassFourSignedCarry

/-!
Two ways to access the same arbitrarily long record. The parallel
view uses the raw cells at launch. The serial view reads one fixed
physical site at increasing delays. Each is a bijection between
clock phases modulo 2^w and w-bit words. The maps are calibrated
once for the layout, with no input-specific choices.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
open Ruler
open Arithmetic (Tape)

def distance (i : Nat) := (-ray i).toNat

theorem distance.arrival (i : Nat) : ray i+↑(distance i)=0 := by
  have a := distant i
  unfold distance
  omega

theorem distance.bounds (i : Nat) : i<distance i ∧ distance i≤interval i+12 := by
  have a := distant i
  have b := distance.arrival i
  have d := short i
  have e := near i
  unfold ray site at *
  omega

theorem distance.order {i j : Nat} (h : i<j) : distance i<distance j := by
  have a := distance.arrival i
  have b := distance.arrival j
  have e := falling h
  omega

structure View where
  get : Row → Nat → Bool
  rule : ∀ {x y : Row} {i : Nat}, (∀ j>ray i, x j=y j) →
    get x i=(x (ray i) ^^ (y (ray i) ^^ get y i))

def parallel : View where
  get x i := x (ray i)
  rule := by intros;simp

def serial : View where
  get x i := run x (distance i) 0
  rule := by
    intro x y i e
    have h := toggle e (distance i)
    rw [frame,frame,distance.arrival] at h
    exact h

namespace View
variable (v : View)

def word (i : Nat) (x : Row) : Tape := fun k => v.get x (i+k)
def signal (i n : Nat) : Tape := v.word i (group i n)

theorem same {x y : Row} {i : Nat} (h : ∀ j≥ray i, x j=y j) :
    v.get x i=v.get y i := by
  rw [v.rule (y:=y) (fun j hj => h _ (by omega)),h _ (by omega)]
  simp

theorem differs {x y : Row} {i : Nat} (h : Rightmost x y (ray i)) :
    v.get x i=(!v.get y i) := by
  rw [v.rule h.2]
  exact (show ∀ a b c : Bool, a≠b → (a ^^ (b ^^ c))=(!c) by decide) _ _ _ h.1

theorem flip (i n k : Nat) :
    v.signal i (n+2^k) k=(!v.signal i n k) := v.differs (digit i n k)

theorem low (i n k m j : Nat) (hj : j<k) :
    v.signal i (n+2^k*m) j=v.signal i n j := by
  apply v.same
  have lt : ray (i+k)<ray (i+j) := falling (by omega)
  exact fun p hp => preserve i n k m _ (by omega)

theorem periodic (i n w j : Nat) (hj : j<w) :
    v.signal i n j=v.signal i (n%2^w) j := by
  have e := v.low i (n%2^w) w (n/2^w) j hj
  rwa [Nat.mod_add_div] at e

/-- Each first differing binary digit also changes its physical
sample, for either kind of readout. -/
theorem unique (i w n m : Nat) (h : ∀ j<w, v.signal i n j=v.signal i m j) :
    n%2^w=m%2^w := by
  have ordered (a b : Nat) (lt : a<b) (eq : ∀ j<w, v.signal i a j=v.signal i b j) :
      a%2^w=b%2^w := by
    obtain ⟨k,r,e⟩ := decompose (b-a) (by omega)
    have f : b=a+2^k*(2*r+1) := by omega
    by_cases l : k<w
    · have d := v.differs (odd i a k r)
      rw [← f] at d
      have z := eq k l
      change v.get (group i a) (i+k)=v.get (group i b) (i+k) at z
      rw [d] at z
      simp at z
    have u : 2^k=2^w*2^(k-w) := by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
    rw [f,u,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  by_cases e : n=m
  · rw [e]
  by_cases lt : n<m
  · exact ordered n m lt h
  exact (ordered m n (by omega) (fun j hj => (h j hj).symm)).symm

/-- Sequential inverse using just the requested w samples. -/
def compile (i : Nat) (u : Tape) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let n := compile i u k
    if v.signal i n k=u k then n else n+2^k

theorem bound (i : Nat) (u : Tape) (w : Nat) : v.compile i u w<2^w := by
  induction w with
  | zero => simp [compile]
  | succ w ih =>
    rw [compile,Nat.pow_succ]
    split <;> omega

theorem realizes (i : Nat) (u : Tape) (w : Nat) : ∀ j<w,
    v.signal i (v.compile i u w) j=u j := by
  induction w with
  | zero => intro j hj;omega
  | succ w ih =>
    intro j hj
    rw [compile]
    split
    · rename_i h
      by_cases e : j=w
      · rw [e];exact h
      exact ih _ (by omega)
    rename_i h
    by_cases e : j=w
    · rw [e,v.flip]
      exact (show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ h
    have q := v.low i (v.compile i u w) w 1 j (by omega)
    rw [Nat.mul_one] at q
    rw [q,ih j (by omega)]

theorem recover (i n w : Nat) (u : Tape) (h : ∀ j<w, v.signal i n j=u j) :
    v.compile i u w=n%2^w := by
  have e := v.unique i w (v.compile i u w) n
    fun j hj => (v.realizes _ _ _ j hj).trans (h _ hj).symm
  rwa [Nat.mod_eq_of_lt (v.bound _ _ _)] at e

theorem locality (i w : Nat) {u u' : Tape} (h : ∀ j<w, u j=u' j) :
    v.compile i u w=v.compile i u' w := by
  induction w with
  | zero => rfl
  | succ w ih => rw [compile,compile,ih (fun j hj => h j (by omega)),h w (by omega)]

end View
end Rule30.Rotor.Front.Pair.Compass.Four.Signed.Scan
