import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicReset

/-!
A finite-state source supplies the second operand for every register
operation. Its bits need only have a finite-state schedule. The
sequence of register values is computed on the orbit. There is no
instruction input after launch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
set_option Elab.async false
set_option maxRecDepth 10500
set_option maxHeartbeats 6400000

structure Source (n : Nat) where
  operand : Fin n → Bool
  next : Fin n → Fin n

namespace Source

variable {n : Nat} (s : Source n) (q : Fin n)

def slot (q : Fin n) (i : Fin 6) : Fin (6*n) := ⟨6*q.val+i.val,by omega⟩
def label (j : Fin (6*n)) : Fin n := ⟨j.val/6,by omega⟩
def index (j : Fin (6*n)) : Fin 6 := ⟨j.val%6,by omega⟩

def issue (d : Bool) (i : Fin 6) : Op :=
  match i.val with
  | 0 => three
  | 1 => six
  | 2 => if d then one else three
  | 3 => if d then two else six
  | 4 => three
  | _ => if d then eight else six

def deck : Loop.Control (6*n) where
  op j := issue (s.operand (label j)) (index j)
  next j := if index j=5 then slot (s.next (label j)) 0
    else slot (label j) (index j+1)

def phase : Nat → Fin n
  | 0 => q
  | k+1 => s.next (phase k)

def bit (k : Nat) := s.operand (s.phase q k)
def atTurn := Loop.phase s.deck (slot q 0)
def data (w t : Nat) := compute (Loop.trace s.deck (slot q 0) t) w
def row := Loop.boot s.deck (slot q 0)
def pin (w t : Nat) (i : Int) := Rule30.run (s.row q w) (8*t) (0-↑t+i)

theorem label_slot (i : Fin 6) : label (slot q i)=q := Fin.ext (by simp only [label,slot];omega)
theorem index_slot (i : Fin 6) : index (slot q i)=i := Fin.ext (by simp only [index,slot];omega)

theorem instruction (i : Fin 6) :
    s.deck.op (slot q i)=issue (s.operand q) i := by
  rw [deck]
  dsimp only
  rw [label_slot,index_slot]

theorem advance (i : Fin 6) : s.deck.next (slot q i)=
    if i=5 then slot (s.next q) 0 else slot q (i+1) := by
  rw [deck]
  dsimp only
  rw [index_slot,label_slot]

theorem rotate (k : Nat) :
    s.atTurn q (6*k)=slot (s.phase q k) 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    unfold atTurn at *
    rw [Loop.phase,Loop.phase,Loop.phase,Loop.phase,Loop.phase,Loop.phase,ih]
    rw [advance,if_neg (by decide),advance,if_neg (by decide),advance,if_neg (by decide),
      advance,if_neg (by decide),advance,if_neg (by decide),advance,if_pos (by decide)]
    rfl

theorem position (k : Nat) (i : Fin 6) :
    s.atTurn q (6*k+i.val)=slot (s.phase q k) i := by
  have h := s.rotate q k
  unfold atTurn at *
  have l : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h
  · change Loop.phase _ _ (6*k+1)=_
    rw [Loop.phase,h,advance];rfl
  · change Loop.phase _ _ (6*k+2)=_
    rw [Loop.phase,Loop.phase,h,advance,if_neg (by decide),advance];rfl
  · change Loop.phase _ _ (6*k+3)=_
    rw [Loop.phase,Loop.phase,Loop.phase,h,advance,if_neg (by decide),advance,if_neg (by decide),
      advance];rfl
  · change Loop.phase _ _ (6*k+4)=_
    rw [Loop.phase,Loop.phase,Loop.phase,Loop.phase,h,advance,if_neg (by decide),
      advance,if_neg (by decide),advance,if_neg (by decide),advance];rfl
  · change Loop.phase _ _ (6*k+5)=_
    rw [Loop.phase,Loop.phase,Loop.phase,Loop.phase,Loop.phase,h,advance,if_neg (by decide),
      advance,if_neg (by decide),advance,if_neg (by decide),advance,if_neg (by decide),advance];rfl

theorem step (w k : Nat) (i : Fin 6) :
    s.data q w (6*k+i.val+1)=
      transfer (issue (s.bit q k) i) (s.data q w (6*k+i.val)) := by
  have h := s.position q k i
  unfold atTurn at h
  rw [data,Loop.trace,Loop.compute_end,h,instruction]
  rfl

theorem field (w t i : Nat) : s.pin q w t i=(s.data q w t).testBit i :=
  (Loop.invariant s.deck (slot q 0) w t).2 i

theorem operandPin (w k : Nat) :
    s.pin q w (6*k+2) (-8)= !(s.bit q k) := by
  have h : s.atTurn q (6*k+2)=slot (s.phase q k) 2 := s.position q k 2
  unfold atTurn at h
  have e := Loop.read (Loop.invariant s.deck (slot q 0) w (6*k+2)).1 1 (by decide)
  rw [h,instruction,show (0:Int)-↑(6*k+2:Nat)-9+↑(1:Nat)=0-↑(6*k+2:Nat)+(-8) by omega] at e
  apply e.trans
  unfold bit
  cases s.operand (s.phase q k) <;> decide +kernel

end Source
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Trio
