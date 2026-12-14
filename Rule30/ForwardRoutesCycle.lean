import Rule30.ForwardRoutesTable

/-!
Calibrate the full-period return at the load. The prefix repeats,
A inverts, and there is no A term in the action on B at contact.
The selected load phase makes B invert too. Fixing the loaded A
gives an affine action on the three remaining bits.
-/
namespace Rule30.ForwardRoutes
open RingScan ForwardReach
open ForwardBalance (Place Circuit Affine Triple action)
open ForwardWall (Through)

structure Board where
  panel : ForwardSwitch.Block

def Board.base (b : Board) := b.panel.base
def Board.slot (b : Board) := b.panel.slot
def Board.d (b : Board) := b.panel.d
def Board.period (b : Board) := b.panel.period
def Board.flip (b : Board) := (b.slot.mode b.base).flip
def Board.scheme (b : Board) := plan b.slot.code b.flip
def Board.load (b : Board) := b.slot.flight + b.scheme.load
def Board.route (b : Board) := b.slot.flight + b.scheme.route

def Board.frame (b : Board) (z : Tape) (t : Nat) := cells (steps z t) b.d

def Board.input (b : Board) (z : Tape) := b.frame z b.load

def Board.visit (b : Board) (z : Tape) (k : Nat) := b.slot.visit z k

def Board.phase (b : Board) (a : Bool) : Tape :=
  fun i => if i=b.d+1 then a else steps b.base b.load i

def Board.affine (b : Board) (a : Bool) :=
  action (b.phase a) (b.d+1) (b.period/2)

/-- Encode just the two upper toggles of this three-bit map. -/
def index (f : Affine) : Fin 32 :=
  ⟨f.y.toNat + 2*f.p.toNat + 4*f.z.toNat + 8*f.q.toNat + 16*f.r.toNat, by
    rcases f with ⟨x,y,z,p,q,r⟩
    cases x <;> cases y <;> cases p <;> cases z <;> cases q <;> cases r <;> decide⟩

def Board.mode (b : Board) (a : Bool) := index (b.affine a)
def Board.readC (b : Board) (a : Bool) := b.slot.flight+b.scheme.readC a
def Board.correct (b : Board) (a : Bool) := b.slot.flight+b.scheme.correct a (b.mode a)
def Board.finish (b : Board) (a : Bool) := b.slot.flight+b.scheme.finish a (b.mode a)
def Board.next (b : Board) (v : Cells) := update (b.mode v.a) v
def Board.advance (b : Board) (v : Cells) : Nat → Cells
  | 0 => v
  | k+1 => b.next (b.advance v k)

def Active (b : Board) := ForwardSwitch.Active b.panel

def high (v : Cells) : Triple := ⟨v.b,v.c,v.d⟩

theorem upper (f : Affine) (v : Cells) :
    (f.apply (high v)).b = upC (index f) v ∧
    (f.apply (high v)).c = upD (index f) v := by
  have h : ∀ x y z p q r : Bool,
      let i := (index ⟨x,y,z,p,q,r⟩).val
      i.testBit 0=y ∧ i.testBit 1=p ∧ i.testBit 2=z ∧
      i.testBit 3=q ∧ i.testBit 4=r := by decide +kernel
  rcases f with ⟨x,y,z,p,q,r⟩
  obtain ⟨f,g,j,k,l⟩ := h x y z p q r
  simp only [upC,upD,Affine.apply,high,f,g,j,k,l,and_self]

variable {b : Board} {z : Tape}

theorem Active.circuit (h : Active b) : Circuit b.base b.slot := ForwardSwitch.Active.circuit h
theorem Active.span (h : Active b) : b.slot.flight+2128<b.period := ForwardSwitch.Active.span h

theorem Board.bound (b : Board) :
    b.scheme.load < b.scheme.route ∧ b.scheme.route < 2037 := by
  have p := verified b.slot.code
  have q := p.2 b.flip 0 0
  refine ⟨(p.1 b.flip).1,?_⟩
  exact Nat.lt_of_lt_of_le (Nat.lt_trans q.1 (Nat.lt_trans q.2.1 q.2.2.1)) q.2.2.2.1

theorem Active.sample (h : Active b) (a : Through z b.base b.d)
    (t : Nat) (e : t≤2037) :
    b.frame z (b.slot.flight+t) = entry b.slot.code (b.slot.atContact z).index t := by
  have g := h.circuit.arm.copy a
  have l := g.range
  change cells (steps z (b.slot.flight+t)) b.slot.d = _
  rw [steps_add,g.cone.observe (by omega) (by omega) _ (by omega)]
  rfl

theorem Active.early (h : Active b) (a : Through z b.base b.d) :
    let v := b.input z
    let w := b.slot.atContact z
    v.a = (w.a ^^ b.scheme.shift) ∧
    v.b = (w.b ^^ ((!b.flip) && w.a) ^^ b.scheme.bias) ∧
    b.frame z b.route = b.scheme.select v := by
  have := b.bound
  have e := ((verified b.slot.code).1 b.flip).2 (b.slot.atContact z).index
  rw [decode] at e
  dsimp only [Board.input, Board.load, Board.route]
  rw [h.sample a _ (by unfold Board.scheme at *;omega),
      h.sample a _ (by unfold Board.scheme at *;omega)]
  exact e

theorem Active.invert (h : Active b) (a : Through z b.base b.d) :
    (b.input (steps z b.period)).a=(!(b.input z).a) ∧
    (b.input (steps z b.period)).b=(!(b.input z).b) := by
  obtain ⟨u,v,_⟩ := h.early a
  have a' : Through (steps z b.period) b.base b.d := h.circuit.refresh a
  obtain ⟨w,y,_⟩ := h.early a'
  have g := h.circuit.contact a
  have l : (b.slot.atContact (steps z b.period)).a = (!(b.slot.atContact z).a) :=
    congrArg Triple.a g
  have r : (b.slot.atContact (steps z b.period)).b =
      ((b.slot.atContact z).b ^^ b.flip) := congrArg Triple.b g
  rw [w,y,u,v,l,r]
  cases b.flip <;> cases (b.slot.atContact z).a <;>
    simp [Bool.not_xor,Bool.xor_not]

theorem align (a : Through z b.base b.d) :
    Through (steps z b.load) (b.phase (b.input z).a) (b.d+1) := by
  intro i e
  by_cases l : i=b.d+1
  · subst i;rw [Board.phase,if_pos rfl];rfl
  rw [Board.phase,if_neg l]
  exact a.time b.load i (by omega)

theorem Active.reload (h : Active b) (a : Through z b.base b.d) :
    b.input (steps z b.period) = b.next (b.input z) := by
  have c := ForwardBalance.acted (by omega) (align a) (b.period/2)
  have p : 2*(b.period/2)=b.period := h.circuit.even
  rw [p,←steps_add,Nat.add_comm,steps_add] at c
  change high (b.input (steps z b.period)) = (b.affine (b.input z).a).apply
    (high (b.input z)) at c
  obtain ⟨x,y⟩ := h.invert a
  obtain ⟨u,v⟩ := upper (b.affine (b.input z).a) (b.input z)
  rw [←c] at u v
  let q := b.input (steps z b.period)
  change q.c = _ at u
  change q.d = _ at v
  change Cells.mk q.a q.b q.c q.d = _
  change q.a = _ at x
  change q.b = _ at y
  rw [x,y,u,v]
  rfl

theorem Active.future (h : Active b) (a : Through z b.base b.d) (k : Nat) :
    b.input (b.visit z k)=b.advance (b.input z) k := by
  induction k with
  | zero =>
    rw [Board.visit,Place.visit,Nat.mul_zero,steps,Board.advance]
  | succ k ih =>
    have r : b.visit z (k+1)=steps (b.visit z k) b.period := b.slot.advance z k
    have u : Through (b.visit z k) b.base b.d := h.circuit.retain a k
    rw [r,h.reload u,Board.advance,ih]

end Rule30.ForwardRoutes
