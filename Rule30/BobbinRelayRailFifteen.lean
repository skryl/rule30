import Rule30.BobbinRelayRailCountRise

/-!
The period-15 counter. A short certificate can predict more trits than
are supplied by its input. At the unknown end of the profile we branch
over every continuation compatible with the local three-trit law.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 2000000

def legal (q : Signal) : Bool :=
  (q.2.1 != warm || q.1 == hot) &&
  (q.2.2 != warm || q.2.1 == hot) &&
  !(q == (hot,hot,cold))

theorem close (a b c : Carry) (x : Bool) (h : legal (a,b,c)=true) :
    legal (move (a,b,c) x)=true := by
  cases a <;> cases b <;> cases c <;> cases x <;> revert h <;> decide

theorem gate (x : Tape) (n : Nat) : legal (inlet x n)=true := by
  induction n with
  | zero => rfl
  | succ n ih => exact close _ _ _ (x n) ih

def lawful : Trace → Bool
  | a::b::c::t => legal (a,b,c) && lawful (b::c::t)
  | _ => true

theorem valid (x : Tape) (n k : Nat) : lawful (trace x n k)=true := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 | 1 => rfl
    | j+2 =>
      change (legal (inlet x n) && lawful (trace (scan x) n (j+2)))=true
      rw [gate,ih];rfl

def At (x : Tape) (n : Nat) (a : Trace) := trace x n a.length=a

def check (l w : Nat) (b : Trace) : Nat → Trace → Bool
  | 0, a => walk a w.testBit l == b
  | d+1, a => [cold,warm,hot].all fun q =>
      !lawful (a++[q]) || check l w b d (a++[q])

variable {x : Tape} {n l w d : Nat} {a b : Trace}

theorem At.take (h : At x n (a++b)) : At x n a ∧ At (passes x a.length) n b := by
  unfold At at *
  rw [List.length_append,join] at h
  exact List.append_inj h (size _ _ _)

theorem At.extend (h : At x n a) (t : At (passes x a.length) n b) : At x n (a++b) := by
  unfold At at *
  rw [List.length_append,join,h,t]

theorem At.more (h : At x n a) : ∃ q : Carry,At x n (a++[q]) :=
  ⟨state (passes x a.length) n,h.extend (b:=[_]) rfl⟩

theorem sound (h : At x n a) (v : Window x n l w.testBit)
    (t : check l w b d a=true) : At x (n+l) b := by
  induction d generalizing a with
  | zero =>
    rw [check,beq_iff_eq] at t
    have e := (v.sweep h).trans t
    have m := (congrArg List.length e).symm.trans (size _ _ _)
    unfold At
    rw [m];exact e
  | succ d ih =>
    obtain ⟨q,r⟩ := h.more
    have p := valid x n (a++[q]).length
    rw [show trace x n _=_ from r] at p
    have s := List.all_eq_true.mp t q (by cases q <;> simp)
    rw [p,Bool.not_true,Bool.false_or] at s
    exact ih r s


abbrev Plan := List (Nat × Trace)

def width : Plan → Nat
  | [] => 0
  | (l,_)::tail => l+width tail

/-- Each line gives the segment width and the guaranteed output prefix.
We check every compatible input up to that length. -/
def verify (goal : Trace) : Plan → Nat → Trace → Bool
  | [],_,a => a == goal
  | (l,b)::tail,w,a => check l w b (b.length-a.length) a &&
      verify goal tail (w >>> l) b

theorem proven {s : Plan} (h : At x n a) (v : Window x n (width s) w.testBit)
    (t : verify b s w a=true) : At x (n+width s) b := by
  induction s generalizing n w a with
  | nil =>
    rw [verify,beq_iff_eq] at t
    subst b;exact h
  | cons c s ih =>
    obtain ⟨l,z⟩ := c
    rw [verify,Bool.and_eq_true] at t
    rw [width,←Nat.add_assoc]
    rw [width] at v
    have p : Window x n l w.testBit := fun i hi => v i (by omega)
    apply ih (sound h p t.1) _ t.2
    intro i hi
    rw [Nat.add_assoc,v _ (by omega),Nat.testBit_shiftRight]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen
