import Rule30.RingChoiceBroadcast

/-!
A 010 prefix brings every possible incoming inverse-scan state to hot.
An alternating guard advances its usable left end by three sites per
layer. After n scans a width-3n guard has removed all dependence on
earlier inputs, at every site in the protected interval.
-/
namespace Rule30.RingChoice
open RingScan
set_option Elab.async false
set_option maxHeartbeats 2500000

def band (x y : Tape) (a b n : Nat) := ∀ i<n,x (a+i)=y (b+i)
def stripe (x : Tape) (a n : Nat) := ∀ i<n,x (a+i)=decide (i%2=1)

variable {x y : Tape} {a b n r : Nat}

theorem band.truncate (h : band x y a b n) (l : r≤n) : band x y a b r :=
  fun i k => h i (by omega)

theorem band.propagate (h : band x y a b n) (e : state x a=state y b)
    (i : Nat) (l : i≤n) : state x (a+i)=state y (b+i) := by
  induction i with
  | zero => exact e
  | succ i ih => rw [←Nat.add_assoc,←Nat.add_assoc b,state,state,ih (by omega),h _ (by omega)]

theorem band.next (h : band x y a b n) (e : state x a=state y b) :
    band (scan x) (scan y) a b n := by
  intro i l
  exact congrArg Carry.bit (h.propagate e (i+1) l)

theorem stripe.reset (h : stripe x a n) (l : 3≤n) : state x (a+3)=.hot := by
  have u : x a=false := h 0 (by omega)
  have v : x (a+1)=true := h 1 (by omega)
  have w : x (a+2)=false := h 2 (by omega)
  rw [state,state,state,u,v,w]
  cases state x a <;> rfl

theorem stripe.next (h : stripe x a (3+n)) : stripe (scan x) (a+3) n := by
  have s (i : Nat) (l : i≤n) : state x (a+3+i)=if i%2=0 then .hot else .warm := by
    induction i with
    | zero => exact h.reset (by omega)
    | succ i ih =>
      rw [←Nat.add_assoc,state,ih (by omega),Nat.add_assoc a 3 i,h _ (by omega)]
      rcases show i%2=0 ∨ i%2=1 by omega with p|p
      · rw [if_pos p,decide_eq_true (by omega),if_neg (by omega)];rfl
      rw [if_neg (by omega),decide_eq_false (by omega),if_pos (by omega)];rfl
  intro i l
  rw [scan,Nat.add_assoc (a+3),s _ (by omega)]
  split
  · rw [decide_eq_true (by omega)];rfl
  rw [decide_eq_false (by omega)];rfl

theorem wash (t : Nat) (h : stripe x a (3*t)) (e : band x y a b (3*t+n)) :
    band (passes x t) (passes y t) (a+3*t) (b+3*t) n := by
  induction t generalizing x y a b with
  | zero => simpa [passes] using e
  | succ t ih =>
    have h' : stripe y b (3*(t+1)) :=
      fun i l => (e i (by omega)).symm.trans (h i l)
    have eq : state x (a+3)=state y (b+3) := (h.reset (by omega)).trans (h'.reset (by omega)).symm
    have q : band x y (a+3) (b+3) (3*t+n) := by
      intro i l
      rw [Nat.add_assoc,Nat.add_assoc b]
      exact e _ (by omega)
    rw [show 3*(t+1)=3+3*t by omega] at h
    have f := ih h.next (q.next eq)
    rw [Nat.add_assoc,Nat.add_assoc b,show 3+3*t=3*(t+1) by omega] at f
    rw [show t+1=1+t by omega,passes_add,passes_add,show 1+t=t+1 by omega]
    exact f

def Reset (x : Tape) (a n : Nat) := ∀ j<n,state (passes x j) a=.cold

theorem origin (x : Tape) (n : Nat) : Reset x 0 n := fun _ _ => rfl

theorem isolated (f : Reset x a n) (g : Reset y b n)
    (h : band x y a b r) (t : Nat) (l : t≤n) :
    band (passes x t) (passes y t) a b r := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact (ih (by omega)).next ((f t l).trans (g t l).symm)

end Rule30.RingChoice
