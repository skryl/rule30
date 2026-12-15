import Rule30.DoubleTapeThreeLibrary

/-!
A conditional instruction is a table with one selected entry whose
two outcomes are distinct. The other two entries are arbitrary.
All 162 such instructions use the same 11-turn schedule and one
literal bit. Its polarity is fixed by the instruction, never by
the running state. Switching this bit at the fifth return leaves
the following program unchanged.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
set_option Elab.async false

structure Branch where
  atState : State
  off : State
  on : State
  other : State
  last : State
  useful : off≠on

namespace Branch
variable (b : Branch)

def rest (q : State) := if q=b.atState+1 then b.other else b.last
def apply (v : Bool) (q : State) :=
  if q=b.atState then (if v then b.on else b.off) else b.rest q

/-- Orient the merger towards a value already needed by a fixed entry. -/
def reverse := decide (b.other≠b.last ∧ b.on≠b.other ∧ b.on≠b.last)
def pin (v : Bool) := v ^^ b.reverse
def low := if b.reverse then b.on else b.off
def high := if b.reverse then b.off else b.on
def third := if b.high=b.other then b.last else b.other
def first : Map := fun q => if q=b.atState then 2 else if b.rest q=b.high then 1 else 0
def final : Map := fun q => if q=0 then b.low else if q=1 then b.high else b.third

private theorem covering (a z c d : State) :
    a≠z → let h := if decide (c≠d ∧ z≠c ∧ z≠d) then a else z
    let r := if h=c then d else c
    (c≠h → r=c) ∧ (d≠h → r=d) := by decide +revert +kernel

theorem correct (v : Bool) (q : State) :
    b.final (next (gate (b.pin v)) (b.first q))=b.apply v q := by
  by_cases e : q=b.atState
  · rw [apply,first,if_pos e,if_pos e,switched,final,pin,low,high]
    cases b.reverse <;> cases v <;> rfl
  rw [apply,first,if_neg e,if_neg e]
  by_cases m : b.rest q=b.high
  · rw [if_pos m,switched,final,m]
    simp
  rw [if_neg m,switched]
  change b.third=b.rest q
  have h : (b.other≠b.high → b.third=b.other) ∧ (b.last≠b.high → b.third=b.last) :=
    covering b.off b.on b.other b.last b.useful
  unfold rest at m ⊢
  split at m <;> simp_all

def command (v : Bool) (j : Nat) :=
  if j<5 then emit b.first j else if j=5 then gate (b.pin v) else emit b.final (j-6)

theorem split (v : Bool) (s : Script) (q : State) (i : Nat)
    (prog : ∀ j<11, s (i+j)=b.command v j) :
    state s q (i+11)=b.apply v (state s q i) := by
  have x : state s q (i+5)=b.first (state s q i) := block i b.first q (by
    intro j hj
    rw [prog j (by omega),command,if_pos hj])
  have y : s (i+5)=gate (b.pin v) := prog 5 (by decide)
  have z := block (s:=s) (i+6) b.final q (by
    intro j hj
    rw [Nat.add_assoc,prog (6+j) (by omega),command,if_neg (by omega),if_neg (by omega),
      show 6+j-6=j by omega])
  rw [show i+11=i+6+5 by omega,z,state,y,x,b.correct]

end Branch

abbrev Code := Nat → Branch
abbrev Bits := Nat → Bool

def program (a : Code) (p : Bits) : Script := fun i => (a (i/11)).command (p (i/11)) (i%11)
def execute (a : Code) (p : Bits) (q : State) : Nat → State
  | 0 => q
  | i+1 => (a i).apply (p i) (execute a p q i)

variable {x : Row} {a : Code} {p : Bits} {q : State} {i : Nat}

theorem program.command (a : Code) (p : Bits) (i j : Nat) (hj : j<11) :
    program a p (11*i+j)=(a i).command (p i) j := by
  rw [program,show (11*i+j)/11=i by omega,show (11*i+j)%11=j by omega]

theorem program.correct (a : Code) (p : Bits) (q : State) (i : Nat) :
    state (program a p) q (11*i)=execute a p q i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,(a i).split (p i) _ _ _ (program.command a p i),ih,execute]

theorem branch (a : Code) (p : Bits) (q : State) (i : Nat) :
    read (run (input (program a p) q) (4444*i))=execute a p q i := by
  rw [show 4444*i=404*(11*i) by omega,input.read,program.correct]

theorem probe (a : Code) (p : Bits) (q : State) (i : Nat) :
    let x := run (input (program a p) q) (4444*i+2020)
    Live x (program a p) (11*i+5) ((a i).first (execute a p q i)) ∧
      x (-3)=(a i).pin (p i) := by
  have h := (input.live (program a p) q).advance (11*i+5)
  rw [block _ (a i).first _ (fun j hj => by
    rw [program.command _ _ i j (by omega),Branch.command,if_pos hj]),program.correct,
    show 404*(11*i+5)=4444*i+2020 by omega] at h
  have d := h.lower.drive
  rw [program.command a p i 5 (by decide)] at d
  exact ⟨h,Drive.pin (p:=(a i).pin (p i)) d⟩

theorem intervention (h : Live x (program a p) (11*i+5) ((a i).first q)) (v : Bool) :
    Live (run (poke x ((a i).pin v)) 2424) (program a p) (11*(i+1)) ((a i).apply v q) := by
  have c : program a p (11*i+5)=gate ((a i).pin (p i)) :=
    program.command a p i 5 (by decide)
  have z := h.write c ((a i).pin v)
  have g (j : Nat) (hj : j<5) : program a p (11*i+6+j)=emit (a i).final j := by
    rw [Nat.add_assoc,program.command _ _ _ _ (by omega),Branch.command,if_neg (by omega),
      if_neg (by omega),show 6+j-6=j by omega]
  have t := z.next.next.next.next.next
  rw [g 4 (by decide),g 3 (by decide),g 2 (by decide),g 1 (by decide),
    show program a p (11*i+6)=emit (a i).final 0 from g 0 (by decide),
    compiled,(a i).correct] at t
  rw [Nat.mul_succ]
  simpa only [←run_add] using t

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three
