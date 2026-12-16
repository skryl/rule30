import Rule30.TrackPairReadSerial

/-! A time-independent three-state machine reading one Boolean
per ordinary Rule 30 tick. Its transition and output functions
receive neither time nor the strobe period. -/
namespace Rule30.TrackQuorum.Raw
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

inductive State where
  | idle | armed | pending
  deriving DecidableEq, Repr

def step : State → Bool → State
  | .idle, false => .idle
  | .idle, true => .armed
  | .armed, false => .pending
  | .armed, true => .armed
  | .pending, _ => .idle

def out : State → Bool → Bool
  | .pending, false => true
  | _, _ => false

def state (f : Nat → Bool) : Nat → State
  | 0 => .idle
  | t+1 => step (state f t) (f t)

def fires (f : Nat → Bool) (t : Nat) := out (state f t) (f t)

inductive Action where
  | arm | hold | clear | test
  deriving DecidableEq

def value (a : Bool) : State := if a then .armed else .idle
def next (a : Bool) : Action → Bool
  | .hold => a
  | .arm => true
  | _ => false

def announce (a : Bool) : Action → Bool
  | .test => a
  | _ => false

def packet (c : Action) (i : Nat) : Bool :=
  if i<4 then
    match c with
    | .hold => decide (i%2=1)
    | .clear => decide (i≠2)
    | .arm => decide (i≠1)
    | .test => false
  else decide (i%2=1)

variable {f : Nat → Bool} {a : Bool} {t : Nat} {c : Action}

theorem four (s : state f t=value a) (h : ∀i,i<4 → f (t+i)=packet c i) :
    state f (t+4)=value (next a c) ∧
      ∀i,i<4 → fires f (t+i)=(decide (i=1) && announce a c) := by
  have v₀ : f t=packet c 0 := h 0 (by decide)
  have v₁ := h 1 (by decide)
  have v₂ := h 2 (by decide)
  have v₃ := h 3 (by decide)
  have w₁ : state f (t+1)=step (value a) (packet c 0) := by rw [state,s,v₀]
  have w₂ : state f (t+2)=step (step (value a) (packet c 0)) (packet c 1) := by
    rw [show t+2=t+1+1 by omega,state,w₁,v₁]
  have w₃ : state f (t+3)=step (step (step (value a) (packet c 0)) (packet c 1)) (packet c 2) := by
    rw [show t+3=t+2+1 by omega,state,w₂,v₂]
  constructor
  · rw [show t+4=t+3+1 by omega,state,w₃,v₃]
    cases a <;> cases c <;> rfl
  intro i l
  unfold fires
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl
  · rw [Nat.add_zero,s,v₀]
    cases a <;> cases c <;> rfl
  · rw [w₁,v₁]
    cases a <;> cases c <;> rfl
  · rw [w₂,v₂]
    cases a <;> cases c <;> rfl
  rw [w₃,v₃]
  cases a <;> cases c <;> rfl

theorem frame (n : Nat) (s : state f t=value a)
    (h : ∀i,i<4*(n+1) → f (t+i)=packet c i) :
    state f (t+4*(n+1))=value (next a c) ∧
      ∀i,i<4*(n+1) → fires f (t+i)=(decide (i=1) && announce a c) := by
  induction n with
  | zero => exact four s h
  | succ n ih =>
    obtain ⟨u,v⟩ := ih (fun i l => h i (by omega))
    have z (i : Nat) (l : i<4) :
        f (t+4*(n+1)+i)=packet .hold i := by
      rw [Nat.add_assoc,h _ (by omega)]
      unfold packet
      rw [if_neg (by omega),if_pos l, show (4*(n+1)+i)%2=i%2 by omega]
    obtain ⟨b,e⟩ := four u z
    constructor
    · rw [show t+4*(n+1+1)=t+4*(n+1)+4 by omega]
      exact b
    intro i l
    by_cases g : i<4*(n+1)
    · exact v i g
    rw [show t+i=t+4*(n+1)+(i-4*(n+1)) by omega,e _ (by omega),show announce (next a c) .hold=false by rfl,
      Bool.and_false,decide_eq_false (by omega),Bool.false_and]

end Rule30.TrackQuorum.Raw
