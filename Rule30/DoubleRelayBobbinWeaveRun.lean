import Rule30.DoubleRelayBobbinWeave

/-! Every round takes two literal tag generations. The phase at the
beginning of the second generation still selects the entire first
word substitution. A partially depleted generation poses no special
case for the exhaustion equivalence. -/
namespace Rule30.DoubleRelay.Bobbin.Weave
open HiddenTile.Ivy.Fifo (Word)
open Code (epoch cycle pass plus)
set_option Elab.async false

def stream (c : Table) (s : State) := s.2.flatMap (c.write s.1)
def cost (c : Table) (s : State) := 8*s.2.length+(middle (stream c s)).length

def state (c : Table) (s : State) : Nat → State
  | 0 => s
  | k+1 => turn c (state c s k)

def clock (c : Table) (s : State) : Nat → Nat
  | 0 => 0
  | k+1 => clock c s k+cost c (state c s k)

theorem middleAt (c : Table) (s : State) :
    iterateSource CTS.next (start c s) (8*s.2.length)=pivot c s.1 (stream c s) := by
  have h := cycle (start c s)
  rw [show (start c s).tape.length=8*s.2.length from length _,first] at h
  exact h

theorem step (c : Table) (s : State) :
    iterateSource CTS.next (start c s) (cost c s)=start c (turn c s) := by
  rw [cost,plus,middleAt]
  exact (cycle _).trans (second _ _ _)

theorem reached (c : Table) (s : State) (k : Nat) :
    iterateSource CTS.next (start c s) (clock c s k)=start c (state c s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [clock,plus,ih,step,state]

theorem at_round (c : Table) (s : State) (k : Nat) :
    epoch (start c s) (2*k)=start c (state c s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,epoch,epoch,ih,first,second,state];rfl

theorem terminal (c : Table) (s : State) :
    Stops c s ↔ ∃k,(state c s k).2=[] := by
  rw [Stops,Code.boundary]
  have z (k : Nat) : (epoch (start c s) (2*k)).tape=[] ↔ (state c s k).2=[] := by
    rw [at_round]
    exact empty _
  constructor
  · rintro ⟨n,h⟩
    have p (k : Nat) : (epoch (start c s) (n+k)).tape=[] := by
      induction k with
      | zero => exact h
      | succ k ih =>
        rw [Nat.add_succ,epoch,pass]
        simp only [ih,Code.emit]
    exact ⟨n,(z n).mp (by rw [Nat.two_mul];exact p n)⟩
  rintro ⟨n,h⟩
  exact ⟨2*n,(z n).mpr h⟩

end Rule30.DoubleRelay.Bobbin.Weave
