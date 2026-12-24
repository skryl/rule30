import Rule30.Commands

/-! Two pulses compete for a four-site receiver. Each pulse has two
settings. A passing comparison moves the live register east by two
rays and reinstalls its high neighbour. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order

open Commands (Op)

structure Cell where
  a : Nat
  b : Nat
  mode : Bool
  flag : Bool
  deriving DecidableEq, Repr

/-- The answer is used for specification only. The encoder below
places the two pulses by their separate addresses. -/
def Cell.next (c : Cell) (q : Bool) :=
  if c.a≤c.b then !c.flag else (q ^^ c.mode) ^^ c.flag

def Cell.width (c : Cell) := 2*(c.a+c.b+1)

def Cell.ticks (c : Cell) := 16*(c.a+c.b+1)

inductive Pulse
  | quiet
  | left (p : Bool)
  | right (z : Bool)
  deriving DecidableEq, Repr

def Cell.pulse (c : Cell) (i : Nat) : Pulse :=
  if i=2*c.a then .left c.mode else
  if i=2*c.b+1 then .right c.flag else .quiet

private def off : Op := (false,false)
private def one : Op := (false,true)
private def two : Op := (true,false)
private def both : Op := (true,true)

def Pulse.code : Pulse → List Op
  | .quiet => [off,off,off,off,off,off,off,off]
  | .left false => [off,off,two,both,off,off,off,off]
  | .left true => [off,off,two,one,both,off,off,off]
  | .right false => [off,off,one,one,both,off,off,off]
  | .right true => [off,off,one,one,one,both,off,off]

theorem eight (p : Pulse) : p.code.length=8 := by
  cases p with
  | quiet => rfl
  | left p | right p => cases p <;> rfl

theorem begins (p : Pulse) : ∃xs,p.code=(false,false)::xs := by
  cases p with
  | quiet => exact ⟨_,rfl⟩
  | left p | right p => cases p <;> exact ⟨_,rfl⟩

abbrev Four := Bool × Bool × Bool × Bool

def step (v : Four) (u : Op) : Four :=
  let (r,h,j,k) := v
  (localRule u.1 u.2 r,localRule u.2 r h,localRule r h j,localRule h j k)

def fire (p : Pulse) (v : Four) := p.code.foldl step v

def loaded (q : Bool) (v : Four) := v.1=q ∧ v.2.1=true

def clear (v : Four) := v.1=false ∧ v.2.1=false

def carry (q : Bool) : Four := (false,false,q,true)

theorem waitLoaded {v : Four} {q : Bool} (h : loaded q v) :
    loaded q (fire .quiet v) := by
  rcases v with ⟨a,b,c,d⟩
  change a=q ∧ b=true at h
  obtain ⟨rfl,rfl⟩ := h
  cases a <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem waitClear {v : Four} (h : clear v) : clear (fire .quiet v) := by
  rcases v with ⟨a,b,c,d⟩
  change a=false ∧ b=false at h
  obtain ⟨rfl,rfl⟩ := h
  cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem waitCarry (q : Bool) : fire .quiet (carry q)=carry q := by
  cases q <;> rfl

theorem leftFirst {v : Four} {q : Bool} (h : loaded q v) (p : Bool) :
    clear (fire (.left p) v) := by
  rcases v with ⟨a,b,c,d⟩
  change a=q ∧ b=true at h
  obtain ⟨rfl,rfl⟩ := h
  cases p <;> cases a <;> cases c <;> cases d <;> exact ⟨rfl,rfl⟩

theorem rightFirst {v : Four} {q : Bool} (h : loaded q v) (z : Bool) :
    fire (.right z) v=carry ((!q) ^^ z) := by
  rcases v with ⟨a,b,c,d⟩
  change a=q ∧ b=true at h
  obtain ⟨rfl,rfl⟩ := h
  cases z <;> cases a <;> cases c <;> cases d <;> rfl

theorem rightLast {v : Four} (h : clear v) (z : Bool) :
    fire (.right z) v=carry (!z) := by
  rcases v with ⟨a,b,c,d⟩
  change a=false ∧ b=false at h
  obtain ⟨rfl,rfl⟩ := h
  cases z <;> cases c <;> cases d <;> rfl

theorem leftLast (q p z : Bool) :
    fire (.left p) (carry ((!q) ^^ z))=carry ((q ^^ p) ^^ z) := by
  cases q <;> cases p <;> cases z <;> rfl

end Rule30.WriteChain.Strip.Head.Train.Compare.Order
