import Rule30.MarchLogCarry

namespace Rule30.MovingReel.March.Log
open Drive (Command)
open Echo (Agree cell route)
open Sand (Difference)
open ForwardLoom.Braid (view)
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
set_option Elab.async false

variable {x y p q : Row} {a b d : Bool} {m n i j k t : Nat}

/-! A stream of first-input copies and complements. -/
abbrev Tape := Nat → Bool
def op (v : Bool) : Fifo.Gate := fun a _=>a ^^ v
def plan (s : Tape) : Toggle.Plan := fun i=>⟨op (s i),0⟩
def drop (s : Tape) : Tape := fun i=>s (1+i)
def Diff (s r : Tape) (k : Nat) := (∀i<k,s i=r i) ∧ s k≠r k

variable {s r : Tape}

theorem flag (h : a≠b) (p q : Row) :
    Split (Echo.field (Fifo.emit (op a)) p) (Echo.field (Fifo.emit (op b)) q) 0 := by
  constructor
  · intro j l g;omega
  change (Fifo.emit (op a)).arm.testBit 12 ≠ (Fifo.emit (op b)).arm.testBit 12
  cases a <;> cases b <;> first | contradiction | decide +kernel

def rest (p : Row) := route [Cache.keep,Cache.keep,Cache.keep]
  (route Duo.put (Duo.scan (route Duo.take (Toggle.stageIn p))))

theorem start (h : a≠b) (p q : Row) :
    Split (Toggle.install ⟨op a,0⟩ p) (Toggle.install ⟨op b,0⟩ q) 39 :=
  (flag h (rest p) (rest q)).cons Fifo.first

theorem Diff.tail (w : Diff s r (k+1)) : Diff (drop s) (drop r) k := by
  refine ⟨fun i g=>w.1 (1+i) (by omega),?_⟩
  rw [drop,drop,Nat.add_comm 1];exact w.2

theorem rollout (w : Diff s r k) (l : k<n) (u v : Int) :
    Split (Toggle.ahead (plan s) u n) (Toggle.ahead (plan r) v n) (1091*k+39) := by
  induction k generalizing s r n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Toggle.ahead,Toggle.ahead]
      exact start w.2 _ _
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have e := (ih w.tail (show k<n by omega)).step (op (s 0))
      rw [Toggle.ahead,Toggle.ahead,show plan r 0=⟨op (r 0),0⟩ from rfl,
        ←w.1 0 (by omega),show 1091*(k+1)+39=1091*k+39+1091 by omega]
      exact e

def seed (s : Tape) (n : Nat) (a b : Bool) := Toggle.finite (plan s) n a b
def pos (k : Nat) : Int := -118-1091*↑k

theorem launch (a b : Bool) (w : Diff s r k) (l : k<n) :
    Difference (seed s n a b) (seed r n a b) (pos k) := by
  have e : Split _ _ (1091*k+39+78) := (rollout w l (Toggle.phase (plan s) n)
    (Toggle.phase (plan r) n)).many [Cache.keep,Cache.keep]
  unfold pos
  constructor
  · rw [seed,seed,Toggle.finite,Toggle.finite,if_pos (by omega),if_pos (by omega),
      show -118-1091*(k:Int)= -1-↑(1091*k+39+78:Nat) by omega]
    exact e.2
  intro j g
  rw [seed,seed,Toggle.finite,Toggle.finite]
  split
  · exact e.1 _ (by omega) (by omega)
  rfl

end Rule30.MovingReel.March.Log
