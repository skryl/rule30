import Rule30.DoubleTapeThreeStream

/-!
All 27 functions on a trit in exactly five turns. The controller
takes the function table as data and makes no use of the trit.
One ordinary orbit executes the full sequence of tables.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
set_option Elab.async false

abbrev Map := State → State
abbrev Program := Nat → Map

/-- Five base-three digits, most significant command first. -/
def index (a b c : State) := 9*a.val+3*b.val+c.val
def word (a b c : State) :=
  [235,145,144,45,189,108,46,109,190,178,97,93,138,219,135,90,50,194,
    177,94,96,91,192,48,139,140,221][index a b c]!
def digit (w t : Nat) : Key := ⟨(w/3^(4-t))%3,by omega⟩
def emit (f : Map) (t : Nat) := digit (word (f 0) (f 1) (f 2)) t
def compile (p : Program) : Script := fun i => emit (p (i/5)) (i%5)
def eval (p : Program) (q : State) : Nat → State
  | 0 => q
  | n+1 => p n (eval p q n)

private def five (w : Nat) (q : State) :=
  next (digit w 4) (next (digit w 3) (next (digit w 2)
    (next (digit w 1) (next (digit w 0) q))))

private theorem all (a b c q : State) :
    five (word a b c) q=(if q=0 then a else if q=1 then b else c) := by
  decide +revert +kernel

theorem compiled (f : Map) (q : State) :
    next (emit f 4) (next (emit f 3) (next (emit f 2)
      (next (emit f 1) (next (emit f 0) q))))=f q := by
  refine (all (f 0) (f 1) (f 2) q).trans ?_
  rcases (show ∀ x : State, x=0 ∨ x=1 ∨ x=2 by decide) q with rfl|rfl|rfl <;> rfl

theorem block {s : Script} (i : Nat) (f : Map) (q : State)
    (h : ∀ j<5, s (i+j)=emit f j) :
    state s q (i+5)=f (state s q i) := by
  rw [state,state,state,state,state,h 4 (by decide),h 3 (by decide),h 2 (by decide),
    h 1 (by decide),show s i=emit f 0 from h 0 (by decide),compiled]

theorem compile.correct (p : Program) (q : State) (n : Nat) :
    state (compile p) q (5*n)=eval p q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,block _ (p n) _ ?_,ih,eval]
    intro i hi
    rw [compile,show (5*n+i)/5=n by omega,show (5*n+i)%5=i by omega]

theorem controller (p : Program) (q : State) (n : Nat) :
    Live (run (input (compile p) q) (2020*n)) (compile p) (5*n) (eval p q n) := by
  rw [show 2020*n=404*(5*n) by omega,←compile.correct]
  exact (input.live _ _).advance _

theorem physical (p : Program) (q : State) (n : Nat) :
    let x := input (compile p) q
    read (run x (2020*n))=eval p q n ∧
    read (run x (2020*(n+1)))=p n (read (run x (2020*n))) := by
  dsimp only
  rw [(controller p q n).read,(controller p q (n+1)).read,eval]
  exact ⟨rfl,rfl⟩

theorem periodic (p : Program) (q : State) (a d : Nat) (pos : 0<d)
    (e : ∀ j, p (a+d+j)=p (a+j)) :
    Pulse.eventuallyRepeats (input (compile p) q) := by
  apply (input.live (compile p) q).periodic (5*a) (5*d) (by omega)
  intro j
  rw [compile,compile,show (5*a+5*d+j)/5=a+d+j/5 by omega,
    show (5*a+j)/5=a+j/5 by omega,e,show (5*a+5*d+j)%5=(5*a+j)%5 by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
