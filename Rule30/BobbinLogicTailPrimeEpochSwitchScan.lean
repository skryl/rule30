import Rule30.BobbinLogicTailPrimeEpochSwitchMarkerPair

/-! A deterministic word operation derived independently of the geometry.
Each cell is read, a new two-bit state is passed to the next cell,
and that same state is encoded into the cell for the next sweep. -/

namespace Rule30.WriteChain.Scan

abbrev Cell := Bool × Bool
abbrev Word := Nat → Cell
abbrev Port := Bool × Bool

/-- The state (A,H), together with selector X and operand Y, determines
a live computed output B and a new selector K. -/
def send (u : Port) (v : Cell) : Port :=
  (Marker.gate u.1 v.1 v.2, v.1 ^^ (u.1 || u.2))

def store (u : Port) : Cell := (u.2,u.1 ^^ u.2)
def get (v : Cell) : Port := (v.2 ^^ v.1,v.1)
def write (u : Port) (v : Cell) := store (send u v)

theorem readback (u : Port) : get (store u) = u := by
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> rfl

theorem stored (v : Cell) : store (get v) = v := by
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> rfl

/-- The live decision chooses the write. A high output from the
preceding cell always flips X and holds Y. A low output applies
the incoming H to X, then uses the resulting X to update Y. -/
theorem decision (u : Port) (v : Cell) :
    write u v = if u.1 then (!v.1,v.2) else
      (v.1 ^^ u.2, v.2 ^^ (v.1 ^^ u.2)) := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

/-- Knowing the incoming state suffices to recover the old cell. -/
def recover (u : Port) (v : Cell) : Cell :=
  (v.1 ^^ (u.1 || u.2), v.2 ^^ (!u.1 && v.1))

theorem invert (u : Port) (v : Cell) : recover u (write u v) = v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

theorem forward (u : Port) (v : Cell) : write u (recover u v) = v := by
  obtain ⟨a,b⟩ := u
  obtain ⟨x,y⟩ := v
  cases a <;> cases b <;> cases x <;> cases y <;> rfl

def flow (start : Port) (w : Word) : Nat → Port
  | 0 => start
  | i+1 => send (flow start w i) (w i)

def sweep (start : Port) (w : Word) : Word := fun i => write (flow start w i) (w i)

def evolve (ports : Nat → Port) (w : Word) : Nat → Word
  | 0 => w
  | t+1 => sweep (ports t) (evolve ports w t)

/-- Read exactly the outgoing state from the revised word. -/
theorem handoff (u : Port) (w : Word) (i : Nat) :
    get (sweep u w i) = flow u w (i+1) := readback _

/-- One sweep's inverse is a radius-one update on the written word.
It needs only the preceding written cell, except at index zero. -/
def undo (u : Port) (v : Word) : Word
  | 0 => recover u (v 0)
  | i+1 => recover (get (v i)) (v (i+1))

theorem backwards (u : Port) (w : Word) : undo u (sweep u w) = w := by
  funext j
  cases j with
  | zero => exact invert _ _
  | succ i => rw [undo,handoff,sweep,invert]

theorem onto (u : Port) (w : Word) : sweep u (undo u w) = w := by
  funext i
  induction i with
  | zero => exact forward _ _
  | succ i ih =>
    have h : flow u (undo u w) (i+1)=get (w i) := (handoff _ _ _).symm.trans
      (congrArg get ih)
    rw [sweep,h,undo,forward]

end Rule30.WriteChain.Scan
