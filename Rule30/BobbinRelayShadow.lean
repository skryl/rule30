import Rule30.RingPhysical

/-!
Three literal inputs a,b,1 followed by 0. Everywhere from the fourth
ray onward, every tick depends on a and b only through their AND.
The rest of the tape is arbitrary and identical in both trials.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Shadow
open RingScan
set_option Elab.async false

def load (a b : Bool) (s : Tape) : Tape
  | 0 => a
  | 1 => b
  | 2 => true
  | 3 => false
  | k+4 => s k

abbrev Window := Bool × Bool × Bool × Bool
def first (x : Tape) : Window := (x 0,x 1,x 2,x 3)
def next (q : Window) : Window :=
  (q.1,q.2.1 ^^ q.1,q.2.2.1 ^^ (q.2.1 || q.1),q.2.2.2 ^^ (q.2.2.1 || q.2.1))

def evolve (a b : Bool) : Nat → Window
  | 0 => (a,b,true,false)
  | k+1 => next (evolve a b k)

theorem small (a b : Bool) (s : Tape) (t : Nat) :
    first (steps (load a b s) t) = evolve a b t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,← ih]; rfl

theorem period (a b : Bool) (t : Nat) : evolve a b (t+4)=evolve a b t := by
  induction t with
  | zero => decide +revert +kernel
  | succ t ih => rw [Nat.succ_add,evolve,ih,evolve]

def emit (q : Window) := (q.2.2.2,q.2.2.2 || q.2.2.1)

theorem shield (a b : Bool) (t : Nat) :
    emit (evolve a b t) = emit (evolve (a && b) (a && b) t) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<4
    · have table (a b : Bool) (i : Fin 4) :
          emit (evolve a b i.val) = emit (evolve (a && b) (a && b) i.val) := by
        decide +revert +kernel
      exact table a b ⟨t,h⟩
    rw [← Nat.sub_add_cancel (show 4≤t by omega),period,period]
    exact ih _ (by omega)

theorem edge (a b : Bool) (s : Tape) (t : Nat) :
    let x := steps (load a b s) t
    let y := steps (load (a && b) (a && b) s) t
    x 3 = y 3 ∧ (x 3 || x 2) = (y 3 || y 2) := by
  have e := shield a b t
  rw [← small a b s,←small (a && b) (a && b) s] at e
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem equal (a b : Bool) (s : Tape) (t i : Nat) (hi : 3 ≤ i) :
    steps (load a b s) t i = steps (load (a && b) (a && b) s) t i := by
  induction t generalizing i with
  | zero =>
    match i with
    | 0 | 1 | 2 => omega
    | 3 | _+4 => rfl
  | succ t ih =>
    match i with
    | 0 | 1 | 2 => omega
    | 3 => exact (edge _ _ _ _).1
    | 4 => rw [steps,steps,push,push,ih 4 (by decide),(edge _ _ _ _).2]
    | k+5 => rw [steps,steps,push,push,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem half (a b c d : Bool) (s : Tape) (h : (a && b)=(c && d))
    (t i : Nat) (hi : 3 ≤ i) :
    run (row (load a b s)) t (↑t-↑i) = run (row (load c d s)) t (↑t-↑i) := by
  have eq : steps (load a b s) t i = steps (load c d s) t i := (equal a b s t i hi).trans (by rw [h];exact (equal c d s t i hi).symm)
  rw [←run_eq,←run_eq] at eq
  simpa only [atTime,Cascade.frame,Int.zero_add] using eq

theorem gate (a b : Bool) (s : Tape) (k : Nat) :
    run (row (load a b s)) (4*k+2) (↑(4*k+2:Nat)-3)=(a && b) := by
  have e : (evolve a b (4*k+2)).2.2.2=(a && b) := by
    induction k with
    | zero => decide +revert +kernel
    | succ k ih =>
      rw [show 4*(k+1)+2=4*k+2+4 by omega,period]
      exact ih
  rw [←small _ _ s,← run_eq] at e
  simpa only [first,atTime,Cascade.frame,Int.zero_add] using e

end Rule30.ForwardLoom.Bobbin.Relay.Shadow
