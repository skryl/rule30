import Rule30.BobbinLogicReturnCyclerTwinSource

/-!
One move of a two-symbol, two-way Turing tape takes two stack
transitions. The first always accesses the western stack. One pop
and one push, in either order, take 244 complete source sweeps.
-/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing
set_option Elab.async false
set_option maxRecDepth 18000

structure Move (σ : Type) where
  state : σ
  write : Bool
  left : Bool

structure Config (σ : Type) where
  state : σ
  head : Bool
  west : List Bool
  east : List Bool

abbrev Machine (σ : Type) := σ → Bool → Move σ
abbrev Test (σ : Type) := σ → Bool → Bool
variable {σ : Type} (m : Machine σ) (test : Test σ)

/-- Nearest cells come first. A missing cell is blank. -/
def step (c : Config σ) : Config σ :=
  let d := m c.state c.head
  if d.left then ⟨d.state,c.west.headD false,c.west.tail,d.write::c.east⟩
  else ⟨d.state,c.east.headD false,d.write::c.west,c.east.tail⟩

def digit (b : Bool) : Digit := if b then 2 else 1

def encode : List Bool → Nat
  | [] => 0
  | b::v => 25*encode v+(digit b).val

def peek : List Bool → Digit
  | [] => 0
  | b::_ => digit b

def sense (r : Digit) := r==2

theorem valid (v : List Bool) : Legal (peek v) := by
  cases v with
  | nil => exact (by decide : Legal (peek []))
  | cons b v => exact (show ∀x, Legal (digit x) by decide) b

theorem unpack (v : List Bool) :
    encode v=25*encode v.tail+(peek v).val := by cases v <;> rfl

theorem readCell (v : List Bool) : sense (peek v)=v.headD false := by
  cases v with
  | nil => rfl
  | cons b v => cases b <;> rfl

def pop (b : Bool) : Op := ⟨1,0,b⟩
def push (b d : Bool) (r : Digit) : Op := ⟨625,25*r.val+(digit d).val,b⟩

theorem pushed (b d : Bool) (v : List Bool) :
    value (push b d (peek v)) (encode v.tail)=encode (d::v) := by
  rw [encode,unpack v]
  simp only [value,push]
  omega

theorem popped (b : Bool) (n : Nat) : value (pop b) n=n := by
  simp [value,pop]

theorem popTime (b : Bool) : cost (pop b)=48 := rfl
theorem pushTime (b d : Bool) (r : Digit) : cost (push b d r)=196 := by
  change 48+(Calls.Tail.shifts 4).length=196
  rw [Calls.Tail.width]

inductive Phase (σ : Type)
  | head (s : σ) (b : Bool)
  | save (s : σ) (b d : Bool)
  | take (s : σ)

def code : Phase σ → Digit → Op
  | .head s b,r =>
    if (m s b).left then pop (test s b) else push (test s b) (m s b).write r
  | .save _ _ d,r => push false d r
  | .take _,_ => pop false

def nextPhase : Phase σ → Digit → Phase σ
  | .head s b,r =>
    if (m s b).left then .save (m s b).state (sense r) (m s b).write
    else .take (m s b).state
  | .save s b _,_ => .head s b
  | .take s,r => .head s (sense r)

theorem positive : Positive (code m test) := by
  intro s r
  cases s <;> rw [code]
  · split <;> exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _
  · exact Nat.zero_lt_succ _

def atHead (c : Config σ) : Phase σ := .head c.state c.head
def probes (c : Config σ) := [peek c.west,peek c.east]

theorem twice (c : Config σ) :
    Walk (code m test) (nextPhase m) (atHead c) (encode c.west) (encode c.east)
      (probes c) (atHead (step m c)) (encode (step m c).west) (encode (step m c).east) 244 := by
  let u := nextPhase m (atHead c) (peek c.west)
  let a := code m test (atHead c) (peek c.west)
  let b := code m test u (peek c.east)
  have h : Walk (code m test) (nextPhase m) (atHead c) (encode c.west) (encode c.east)
      (probes c) (nextPhase m u (peek c.east)) (value a (encode c.west.tail))
      (value b (encode c.east.tail)) (cost a+cost b) := by
    rw [unpack c.west,unpack c.east,probes]
    exact .next (valid _) (.next (valid _) (.stop _ _ _))
  by_cases t : (m c.state c.head).left=true <;>
    simpa only [step,atHead,a,b,u,code,nextPhase,t,Bool.false_eq_true,if_true,if_false,readCell,pushed,
      popped,pushTime,popTime] using h

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Turing
