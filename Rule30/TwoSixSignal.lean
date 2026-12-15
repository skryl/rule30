import Rule30.TwoSixRun

/-!
One finite transducer, with one-symbol delay. A label and a low
digit fix the next label and arithmetic mode. After that, two saved
digits suffice. All symbols are label letters or one of six digits.
The transducer is a specification for a diagonal implementation.
-/
namespace Rule30.Two.Six.Signal
abbrev Digit := Fin 6
abbrev Letter (Q : Type) := Sum Q Digit
abbrev Tape (Q : Type) := Nat → Letter Q

inductive Memory (Q : Type) where
  | idle
  | wait (q : Q)
  | scan (m : Mode) (a b : Digit)

variable {Q : Type}

def zero : Letter Q := .inr 0
def value (n : Nat) : Digit := ⟨n%6,Nat.mod_lt _ (by decide)⟩

def emit (p : Q → Instr Q) (s : Memory Q) (x : Letter Q) : Memory Q × Letter Q :=
  match s,x with
  | _,.inl q => (.wait q,zero)
  | .idle,.inr _ => (.idle,zero)
  | .wait q,.inr d =>
    let u := select q d.val (p q)
    (.scan u.2 0 d,.inl u.1)
  | .scan m a b,.inr d => (.scan m b d,.inr (value (gate m a.val b.val d.val)))

def stage (p : Q → Instr Q) (w : Tape Q) : Nat → Memory Q × Letter Q
  | 0 => emit p .idle (w 0)
  | k+1 => emit p (stage p w k).1 (w (k+1))

def turn (p : Q → Instr Q) (w : Tape Q) : Tape Q := fun k => (stage p w k).2

def delay (w : Tape Q) : Tape Q
  | 0 => zero
  | i+1 => w i

def load (s : State Q) : Tape Q
  | 0 => .inl s.pc
  | i+1 => .inr (value (s.data i))

def clean (s : State Q) := ∀ i, s.data i<6

theorem clean_encode (c : Config Q) : clean (encode c) :=
  fun _ => Nat.mod_lt _ (by decide)

theorem after_delay (p : Q → Instr Q) (w : Tape Q) (k : Nat) :
    stage p (delay w) (k+1)=stage p w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stage,ih,delay,stage]

theorem commute (p : Q → Instr Q) (w : Tape Q) :
    turn p (delay w)=delay (turn p w) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => exact congrArg Prod.snd (after_delay p w k)

theorem digit_eq {d : Nat} (h : d<6) : (value d).val=d := Nat.mod_eq_of_lt h

theorem memory (p : Q → Instr Q) (s : State Q) (h : clean s) (i : Nat) :
    (stage p (load s) (i+1)).1=
      .scan (select s.pc (s.data 0) (p s.pc)).2 (value (prev s.data i)) (value (s.data i)) := by
  induction i with
  | zero =>
    simp only [stage,load,emit,digit_eq (h 0),prev]
    rfl
  | succ i ih => rw [stage,ih,load,emit,prev]

theorem transform (p : Q → Instr Q) (s : State Q) (h : clean s) :
    turn p (load s)=delay (load (next p s)) := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => simp only [turn,stage,load,emit,delay,next,digit_eq (h 0)]
    | succ i =>
      have b : prev s.data i<6 := by cases i with
        | zero => exact (by decide : 0<6)
        | succ i => exact h _
      rw [turn,stage,memory _ _ h,load,emit,delay,load]
      simp only [next,update,digit_eq b,digit_eq (h i),digit_eq (h (i+1))]

theorem instruction (p : Q → Instr Q) (c : Config Q) :
    turn p (load (encode c))=delay (load (encode (step p c))) := by
  rw [transform _ _ (clean_encode _),action]

end Rule30.Two.Six.Signal
