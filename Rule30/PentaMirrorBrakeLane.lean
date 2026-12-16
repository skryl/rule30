import Rule30.PentaMirrorBrakeAlong
import Rule30.PentaMirrorEcho

/-! Remove the moving color field from the state. The update consults
a static installation and advances the 29-cell row by ordinary Rule 30. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


structure State where
  ring : Row
  mark : Bits
  east : Bits
  last : Bits
  west : Bits

def attach (x : Row) (z : Lane) : State := ⟨x,z.mark,z.east,z.last,z.west⟩
def view (p : Nat → Panel) (s : State) : Lane :=
  ⟨fun i => gate (p i) (read s.ring i),s.mark,s.east,s.last,s.west⟩
def update (p : Nat → Panel) (s : State) (x : Bool) :=
  attach (step s.ring) (tick (view p s) x)

def initial : State :=
  ⟨seed,fun i => decide (i=0),fun _ => false,fun _ => false,fun _ => false⟩

def state (p : Nat → Panel) (b : Bits) : Nat → State
  | 0 => initial
  | t+1 => update p (state p b t) (b t)

theorem sameStep (p : Nat → Panel) (z : Lane) (x : Bool) (y : Row)
    (e : ∀i,z.mark i=true → gate (p i) (read y i)=z.color i) :
    update p (attach y z) x=attach (step y) (tick z x) := by
  have a : stay (view p (attach y z))=stay z := by
    funext i
    cases h : z.mark i with
    | false => simp [stay,view,attach,h]
    | true => simp [stay,view,attach,e i h]
  have b : move (view p (attach y z))=move z := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      cases h : z.mark i with
      | false => simp [move,view,attach,h]
      | true => simp [move,view,attach,e i h]
  have r : reflect (view p (attach y z)) x=reflect z x := by
    funext i
    cases h : z.mark i with
    | false => simp [reflect,view,attach,h]
    | true => simp only [reflect,view,attach,e i h];rfl
  rw [update,tick,tick,a,b,r];rfl

variable {D N : Nat} (g : Good D N)
include g

theorem follows (b : Bits) (t : Nat) :
    state (field D N) b t=attach (run seed t) (lane D N b t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,ih,run,lane]
    apply sameStep
    intro i h
    rw [Mirror.shift,(marked D N b t i).mp h]
    exact agrees g t

theorem exact (b : Bits) (t : Nat) :
    (state (field D N) b t).west 0=true ↔
      ∃k,t=due D N k ∧ b (send k)=true := by
  rw [follows g]
  exact returned g b t

end Rule30.Penta.Mirror.Brake
