import Rule30.DoubleLiveLadderProgram
import Rule30.TransitFrontRegister

/-!
A physical unary total is read on lower carry rays at the return
test. Its date is reached from either leg by looking for the
first direction write and, on the outward leg, one extra period.
No register or source label is retained between observations.
-/
namespace Rule30.Two.Ladder
open Transit.Front (Rays)

def word (n : Nat) (j : Nat) := decide (j<n)
def Unary (r : Nat → Int) (i : Nat) (x : Row) (n : Nat) :=
  ∀ j≤n, x (r (i+1+j))=word n j

def total (r : Nat → Int) (i : Nat) (x : Row) :=
  Odometer.first (fun j => !x (r (i+1+j))) i

def horizon (i : Nat) (o : Bool) (k : Nat) := if o then k+P i else k

structure Window (r : Nat → Int) (x : Row) (i n : Nat) (o : Bool) (k : Nat) : Prop where
  field : Field r x
  enough : 2≤n
  odd : n%2=1
  room : n≤i
  short : high n<P i
  valid : k≤if o then high n else 2*n
  raw : Flat x (r i) o k
  mass : Unary r i (beat x (horizon i o k)) n
  mirror : o=true → Flat (beat x (P i+k-2*n)) (r i) false (2*n)

def read (r : Nat → Int) (i : Nat) (x : Row) :=
  let o := x (r i)
  let k := left x (r i) i
  let n := total r i (beat x (horizon i o k))
  state n o k

variable {r : Nat → Int} {i n k : Nat} {x : Row} {o : Bool}

theorem Unary.readback (h : Unary r i x n) (l : n≤i) : total r i x=n := by
  let f (j : Nat) := !x (r (i+1+j))
  let k := total r i x
  obtain ⟨u,v,w⟩ := Odometer.first_spec f i
  change k≤i at u
  by_cases a : n<k
  · have e : f n=false := v n a
    simp [f,h _ (Nat.le_refl _),word] at e
  by_cases b : k=n
  · exact b
  have g : f k=false := by unfold f;rw [h _ (by omega),word,decide_eq_true (by omega)];rfl
  have q : k=i := w g
  omega

theorem Window.small (h : Window r x i n o k) : k<P i := by
  have a := h.valid
  have b := h.short
  unfold high at a b
  split at a <;> omega

theorem Window.readback (h : Window r x i n o k) : read r i x=state n o k := by
  rw [read,h.raw.raw,h.raw.read h.small,h.mass.readback h.room]

theorem Window.test (h : Window r x i n o k)
    (t : (read r i x).pc=.drain ∨ ∃ b, (read r i x).pc=.back b) :
    flag x (r i)=decide ((if o then (read r i x).x else (read r i x).y)=0) := by
  rw [h.readback] at t ⊢
  rw [h.raw.zero.1]
  cases o with
  | false =>
    by_cases p : k%2=1
    · simp [state,Ladder.odd,p] at t
    simp [state];omega
  | true =>
    by_cases a : k=high n
    · simp [state,a] at t
    by_cases b : k=2*n+1
    · simp [state,b,high] at t
    by_cases p : k%2=1
    · simp [state,Ladder.odd,p,a,b] at t
    simp [state,a,b];omega

theorem Field.skip (h : Field r x) (i t d : Nat) :
    beat x (t+P (i+1)*d) (r i)=beat x t (r i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,show P (i+1)=P i+P i by rw [P,P,Nat.pow_succ,Nat.mul_two],
      ←Nat.add_assoc,h.toggle,h.toggle,Bool.not_not,←show P (i+1)=P i+P i by rw [P,P,Nat.pow_succ,Nat.mul_two],ih]

theorem Field.copy (h : Field r x) (g : Flat (beat x k) (r i) o n) (d : Nat) :
    Flat (beat x (k+P (i+1)*d)) (r i) o n := by
  have e (t : Nat) :
      beat (beat x (k+P (i+1)*d)) t (r i)=beat (beat x k) t (r i) := by
    rw [←combine,←combine,Nat.add_right_comm,h.skip]
  exact ⟨fun t l => (e t).trans (g.1 t l),(e _).trans g.2⟩

theorem Field.reserve (h : Field r x) (i n t : Nat) :
    ∃ d, d<2^(n+1) ∧ Unary r i (beat x (t+P (i+1)*d)) n := by
  obtain ⟨a,g⟩ := h.rays.finds (i+1) (310*t) (n+1) (word n)
  refine ⟨_,a,?_⟩
  intro j l
  rw [beat,Nat.mul_add,←Nat.mul_assoc]
  exact g j (by omega)

theorem Field.load (h : Field r x) (n lo : Nat) (a : 2≤n) (b : n%2=1) :
    ∃ i t, lo<i ∧ t<2*P i*(2^(n+1)) ∧
      Window r (beat x t) i n true (high n) := by
  obtain ⟨u,g⟩ := h.still (high n)
  let i := lo+1+n+u
  obtain ⟨k,l,m,f⟩ := h.acquire (i:=i) (g _ (by unfold i;omega))
  obtain ⟨d,e,w⟩ := h.reserve i n (k+horizon i true (high n))
  have copy := h.copy f d
  refine ⟨i,k+P (i+1)*d,by unfold i;omega,?_,
    h.after _,a,b,by unfold i;omega,m,Nat.le_refl _,copy,?_,?_⟩
  · have y := Nat.mul_le_mul_left (2*P i) e
    rw [Nat.mul_succ] at y
    rw [show P (i+1)=2*P i by rw [P,P,Nat.pow_succ,Nat.mul_comm]]
    omega
  · rw [←combine,Nat.add_right_comm]
    exact w
  intro _
  have u := ((h.after _).complement copy).forward 2 (by unfold high;omega)
  rw [←combine,show high n-2=2*n by unfold high;omega] at u
  rw [show P i+high n-2*n=P i+2 by unfold high;omega]
  exact u

end Rule30.Two.Ladder
