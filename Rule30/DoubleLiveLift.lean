import Rule30.DoubleLiveLadderWitness

/-!
A persistent register above a working direction ray. The first n
rays are high, the next ray is the delimiter, and the following
one selects transfer or increment. Each increment preserves that
prefix and writes the new bead, delimiter and mode using two
physical probes and one of four delays.
-/
namespace Rule30.Two.Lift
open Ladder (Field P beat beat_zero combine)
open Transit.Front (Rays)

def stride (n : Nat) := P (n+2)
def slow (x : Row) (n k : Nat) := beat x (stride n*k)
def level (n i : Nat) := n+2+i

structure Stored (r : Nat → Int) (x : Row) (n : Nat) (mode : Bool) : Prop where
  field : Field r x
  prefix_ones : ∀ j<n, x (r j)=true
  stop : x (r n)=false
  marker : x (r (n+1))=mode

def mass (r : Nat → Int) (i : Nat) (x : Row) := Odometer.first (fun j => !x (r j)) i
def mode (r : Nat → Int) (i : Nat) (x : Row) := x (r (mass r i x+1))

variable {r : Nat → Int} {x : Row} {i j n k t : Nat} {b c : Bool}

theorem stride_pos (n : Nat) : 0<stride n := Nat.two_pow_pos _

theorem slow_zero (x : Row) (n : Nat) : slow x n 0=x := by
  rw [slow,Nat.mul_zero,beat_zero]

theorem slow_add (x : Row) (n k t : Nat) :
    slow x n (k+t)=slow (slow x n k) n t := by
  rw [slow,Nat.mul_add,combine];rfl

theorem power_add (n i : Nat) : stride n*P i=P (level n i) := by
  rw [stride,P,P,P,level,←Nat.pow_add]

theorem stable (h : Field r x) (l : i<j) (k : Nat) :
    beat x (P j*k) (r i)=x (r i) := by
  have z := h.rays.right j 0 k (h.rays.earlier l)
  rw [Nat.zero_add,Nat.mul_assoc,Ruler.origin] at z
  exact z

theorem Stored.fixed (h : Stored r x n b) (k : Nat) : Stored r (slow x n k) n b := by
  have e (i : Nat) (l : i<n+2) : slow x n k (r i)=x (r i) := stable h.field l _
  exact ⟨h.field.after _,fun j g => (e _ (by omega)).trans (h.prefix_ones _ g),
    (e _ (by omega)).trans h.stop,(e _ (by omega)).trans h.marker⟩

theorem Stored.read (h : Stored r x n b) (l : n≤i) : mass r i x=n ∧ mode r i x=b := by
  let f (u : Nat) := !x (r u)
  let a := mass r i x
  obtain ⟨_,v,w⟩ := Odometer.first_spec f i
  have g : a=n := by
    by_cases p : n<a
    · have e : f n=false := v n p
      simp [f,h.stop] at e
    by_cases p' : a=n
    · exact p'
    have e : f a=false := by simp [f,h.prefix_ones _ (by omega : a<n)]
    have m : a=i := w e
    omega
  change mass r i x=n at g
  exact ⟨g,by rw [mode,g,h.marker]⟩

theorem turn (f : Field r x) (j : Nat) : beat x (P j) (r j)=(!x (r j)) := by
  simpa only [Nat.zero_add,beat_zero] using f.toggle j 0

theorem above (f : Field r x) (l : i<j) : beat x (P j) (r i)=x (r i) := by
  simpa only [Nat.mul_one] using stable f l 1

theorem Stored.switch (h : Stored r x n b) : Stored r (beat x (P (n+1))) n (!b) :=
  ⟨h.field.after _,fun j g => (above h.field (by omega)).trans (h.prefix_ones _ g),
    (above h.field (by omega)).trans h.stop,by rw [turn h.field,h.marker]⟩

def set (r : Nat → Int) (x : Row) (j : Nat) (b : Bool) :=
  if x (r j)=b then 0 else P j

theorem set_ok (h : Field r x) (j : Nat) (b : Bool) :
    beat x (set r x j b) (r j)=b ∧
    (∀ i<j, beat x (set r x j b) (r i)=x (r i)) := by
  rw [set]
  split
  · rw [beat_zero];exact ⟨by assumption,fun _ _ => rfl⟩
  next a =>
    rw [turn h]
    exact ⟨(show ∀ a b : Bool, a≠b → (!a)=b by decide) _ _ a,fun _ l => above h l⟩

/-- One unconditional bead write, then the next delimiter and marker. -/
def inc (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :=
  let d := P n+set r (beat x (P n)) (n+1) false
  d+set r (beat x d) (n+2) b

theorem inc_bound (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :
    inc r x n b=P n ∨ inc r x n b=3*P n ∨
    inc r x n b=5*P n ∨ inc r x n b=7*P n := by
  unfold inc set
  have e : P (n+1)=2*P n := by rw [P,P,Nat.pow_succ,Nat.mul_comm]
  have g : P (n+2)=4*P n := by rw [P,P,Nat.pow_add,Nat.mul_comm]
  rw [e,g]
  dsimp only
  split <;> split <;> omega

theorem inc_pos (r : Nat → Int) (x : Row) (n : Nat) (b : Bool) :
    0<inc r x n b := by
  have g : 0<P n := Nat.two_pow_pos _
  simp only [inc];omega

theorem Stored.increment (h : Stored r x n b) (c : Bool) :
    Stored r (beat x (inc r x n c)) (n+1) c := by
  let d := P n+set r (beat x (P n)) (n+1) false
  have z := set_ok (h.field.after (P n)) (n+1) false
  have p := set_ok (h.field.after d) (n+2) c
  rw [←combine] at z p
  refine ⟨h.field.after _,?_,(p.2 _ (by omega)).trans z.1,p.1⟩
  intro j l
  refine (p.2 _ (by omega)).trans ((z.2 _ l).trans ?_)
  by_cases a : j=n
  · rw [a,turn h.field,h.stop];rfl
  rw [above h.field (by omega),h.prefix_ones _ (by omega)]

theorem init (h : Field r x) (n : Nat) (b : Bool) :
    ∃ t, 0<t ∧ t≤stride n ∧ Stored r (beat x t) n b := by
  let f (i : Nat) := if i<n then true else if i=n then false else b
  let t := Transit.Front.find x 310 r 0 310 f (n+2)
  obtain ⟨l,g⟩ := h.rays.finds 0 310 (n+2) f
  have e (j : Nat) (p : j<n+2) : beat x (1+t) (r j)=f j := by
    rw [beat,Nat.mul_add,Nat.mul_one]
    simpa only [Transit.Front.sample,t,Nat.zero_add,Nat.pow_zero,Nat.mul_one] using g j p
  refine ⟨1+t,by omega,by unfold stride P;omega,h.after _,?_,?_,?_⟩
  · intro j a
    rw [e _ (by omega),show f j=true by simp [f,a]]
  · rw [e _ (by omega)];simp [f]
  rw [e _ (by omega)];simp [f,show ¬n+1<n by omega]

end Rule30.Two.Lift
