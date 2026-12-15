import Rule30.DoubleTapeProbeDuoY

/-! External program labels and physical branch inputs. Every time
the table asks for a zero test the branch consults the row. No
horizon, anticipated itinerary, or software copy of X or Y occurs
in the controller state. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
set_option Elab.async false

structure Control (Q : Type) where
  pc : Q
  data : Store

variable {Q : Type} {u : Control Q} {c : Two.Config Q}

def branch (q : Q) (s : Store) : Two.Instr Q → Q
  | .incX t | .incY t => t
  | .decX n z => if isXZero s then z else n
  | .decY n z => if isYZero s then z else n
  | .halt => q

def command (s : Store) : Two.Instr Q → Store
  | .incX _ => incX s
  | .incY _ => incY s
  | .decX .. => decX s
  | .decY .. => decY s
  | .halt => pause s

def act (p : Q → Two.Instr Q) (u : Control Q) : Control Q :=
  ⟨branch u.pc u.data (p u.pc),command u.data (p u.pc)⟩

def Matches (u : Control Q) (c : Two.Config Q) : Prop :=
  u.pc=c.pc ∧ Holds u.data c.x c.y

theorem Matches.step (h : Matches u c) (p : Q → Two.Instr Q) :
    Matches (act p u) (Two.step p c) := by
  obtain ⟨q,r⟩ := h
  rw [act,Two.step,q]
  cases p c.pc with
  | incX t => exact ⟨rfl,r.plusX⟩
  | incY t => exact ⟨rfl,r.plusY⟩
  | decX n z =>
    simp only [branch,r.xzero]
    split
    next e => exact ⟨rfl,by simpa only [command,e,Nat.zero_sub] using r.minusX⟩
    exact ⟨rfl,r.minusX⟩
  | decY n z =>
    simp only [branch,r.yzero]
    split
    next e => exact ⟨rfl,by simpa only [command,e,Nat.zero_sub] using r.minusY⟩
    exact ⟨rfl,r.minusY⟩
  | halt => exact ⟨rfl,r.pause⟩

theorem Matches.iterate (h : Matches u c) (p : Q → Two.Instr Q) (n : Nat) :
    Matches (iterateSource (act p) u n) (iterateSource (Two.step p) c n) := by
  induction n generalizing u c with
  | zero => exact h
  | succ n ih => exact ih (h.step p)

def bits (n : Nat) := if n=0 then 0 else Nat.log2 n+1

theorem bits.bound (n : Nat) : n<2^bits n ∧ 2^bits n≤2*n+1 := by
  unfold bits
  split
  next e => subst n;decide
  next e =>
    refine ⟨Nat.lt_log2_self,?_⟩
    rw [Nat.pow_succ]
    have := Nat.log2_self_le e
    omega

def encode (c : Two.Config Q) : Control Q :=
  ⟨c.pc,load (bits (c.x/8)) (bits c.y) c.x c.y⟩

theorem encode.ready (c : Two.Config Q) : Matches (encode c) c := by
  refine ⟨rfl,load.ready ?_ (bits.bound c.y).1⟩
  change c.x<8*2^bits (c.x/8)
  have := (bits.bound (c.x/8)).1
  omega

def execute (p : Q → Two.Instr Q) (c : Two.Config Q) :=
  iterateSource (act p) (encode c)

theorem simulate (p : Q → Two.Instr Q) (c : Two.Config Q) (n : Nat) :
    let a := execute p c n
    let b := iterateSource (Two.step p) c n
    Matches a b ∧
    (isXZero a.data=true ↔ b.x=0) ∧ (isYZero a.data=true ↔ b.y=0) ∧
    (p a.pc=.halt ↔ Two.stopped p b) := by
  have h := (encode.ready c).iterate p n
  exact ⟨h,h.2.xzero,h.2.yzero,by dsimp only [execute];rw [h.1];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel.Bank.Counter.Drive.Octet.Mirror.Duo
