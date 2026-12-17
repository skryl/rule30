import Rule30.GridDelayFiveHead

/-!
Every finite strictly increasing sequence of levels occurs under
the read rule, recurrently and alongside any requested finite
suffix of the generated register. No itinerary is encoded in the
initial row. The choice is a choice of occurrences on one orbit.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

def entryLevel : List Nat → Nat → Nat
  | [], k => k
  | j::_, _ => j

def ordered : List Nat → Nat → Prop
  | [], _ => True
  | j::l, k => j<entryLevel l k ∧ ordered l k

def duration : List Nat → Nat
  | [] => 0
  | j::l => period j+duration l

def follows : List Nat → Nat → Row → Prop
  | [], k, x => active x (tap k)
  | j::l, k, x =>
      move x (tap j) (period j) (tap (entryLevel l k)) ∧ follows l k (frame x (period j))

theorem begin_at {l : List Nat} {k : Nat} {x : Row}
    (h : follows l k x) : active x (tap (entryLevel l k)) := by
  cases l with
  | nil => exact h
  | cons j l => exact h.1.1

theorem end_at {l : List Nat} {k : Nat} {x : Row}
    (h : follows l k x) : active (frame x (duration l)) (tap k) := by
  induction l generalizing x with
  | nil => rw [duration,Ruler.origin];exact h
  | cons j l ih =>
    rw [duration,Ruler.add]
    exact ih h.2

theorem predecessor (j k t : Nat) (l : j<k) (h : active (frame seed t) (tap k)) :
    ∃ b,b+period j=t ∧ move (frame seed b) (tap j) (period j) (tap k) := by
  obtain ⟨a,m,p,rfl⟩ := (active_iff _ _).mp h
  obtain rfl := tap_inj p
  obtain ⟨v,d⟩ := Nat.exists_eq_add_of_le (show j+1≤k from l)
  let u := 2^v*(2*m+1)
  have e : 0<u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
  let r := 2*(u-1)+1
  let b := period j*r
  have a : b+period j=8*2^k*(2*m+1) := by
    unfold b
    rw [←Nat.mul_succ,Nat.succ_eq_add_one,show r+1=2*(2^v*(2*m+1)) by change r+1=2*u;unfold r;omega,
      d,Nat.pow_add,Nat.pow_succ,period]
    simp only [Nat.mul_assoc]
  exact ⟨b,a,fires j (u-1),first_return j r,by rw [←Ruler.add,a];exact h⟩

theorem build (l : List Nat) (k t : Nat) (o : ordered l k) (h : active (frame seed t) (tap k)) :
    ∃ b,b+duration l=t ∧ follows l k (frame seed b) := by
  induction l with
  | nil => exact ⟨t,rfl,h⟩
  | cons j l ih =>
    obtain ⟨b,a,w⟩ := ih o.2
    obtain ⟨c,d,g⟩ := predecessor j (entryLevel l k) b o.1 (begin_at w)
    refine ⟨c,by rw [duration,←Nat.add_assoc,d,a],g,?_⟩
    rw [←Ruler.add,d]
    exact w

/-- Each route recurs with every suffix. The suffix is read at the
final address. The entire choice is witnessed on the original row. -/
theorem itinerary (l : List Nat) (k n : Nat) (o : ordered l k) (w : Nat → Bool) :
    ∃ t<period k*2^(n+1),∀ m,
      let x := frame seed (t+period k*2^(n+1)*m)
      follows l k x ∧
        ∀ j<n,frame x (duration l) (tap (k+(j+1)))=w j := by
  obtain ⟨q,p,u⟩ := same_all k (n+1) (fun a => if a=0 then true else w (a-1))
  have f (m : Nat) : active (epoch k (q+2^(n+1)*m)) (tap k) :=
    ⟨live _ _,by have := (depth k).2;omega,u m 0 (by omega)⟩
  have h := f 0
  rw [Nat.mul_zero,Nat.add_zero] at h
  obtain ⟨t,z,_⟩ := build l k (period k*q) o h
  have q0 := Nat.mul_lt_mul_of_pos_left p (positive k)
  refine ⟨t,by omega,?_⟩
  intro m
  have d : t+period k*2^(n+1)*m+duration l=period k*(q+2^(n+1)*m) := by
    rw [Nat.mul_add,←Nat.mul_assoc (period k)]
    omega
  obtain ⟨b,c,g⟩ := build l k (period k*(q+2^(n+1)*m)) o (f m)
  dsimp only
  constructor
  · rw [show t+period k*2^(n+1)*m=b by omega]
    exact g
  intro j a
  rw [←Ruler.add,d]
  simpa only [period,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    using u m (j+1) (by omega)

end Rule30.Grid.DelayWord.Five
