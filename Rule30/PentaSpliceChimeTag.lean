import Rule30.PentaSpliceChimeScan
import Rule30.PentaSpliceBellSteps

/-! A cyclic tag table without a dedicated last pair. At each
operation the active appendant regenerates a complementary pair
unless the test on mode and wire succeeds. -/
namespace Rule30.Penta.Splice.Chime
set_option Elab.async false
open CTS (Config initial halted)

structure Source where
  tape : Tape
  r : Nat
  loop : tape.repeats 0 r
  test : Bool × Bool → Bool

namespace Source
variable (u : Source) (d : Bool) (k : Nat)

def append (i : Nat) (e : Bool) : List Bool :=
  let a := u.tape.code i
  if u.test (a.1,a.2 || e) then [] else Bell.Tag.pair (op a.1 a.2 e)

def program : CTS.Program where
  size := 2*u.r
  positive := Nat.mul_pos (by decide) u.loop.1
  rules i := u.append (i.val/2) (decide (i.val%2=0))

def cfg (i : Nat) (w : List Bool) : Config u.program :=
  ⟨⟨i%u.program.size,Nat.mod_lt _ u.program.positive⟩,w⟩

def start (d : Bool) := initial u.program (Bell.Tag.pair d)
def stage (d : Bool) (k : Nat) :=
  u.cfg (2*k) (Bell.Tag.pair (u.tape.stateAt d k))
def atStep (d : Bool) (k : Nat) := iterateSource CTS.next (u.start d) k
def ring (d : Bool) (k : Nat) := u.test (pair u.tape d k)
def Clear (d : Bool) (k : Nat) := ∀i,i<k → u.ring d i=false

theorem reduce : u.tape.code (k%u.r)=u.tape.code k := by
  have g (l : Nat) : u.tape.code (k%u.r)=u.tape.code (k%u.r+u.r*l) := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,←Nat.add_assoc,u.loop.2 _ (Nat.zero_le _),←ih]
  simpa only [Nat.mod_add_div] using g (k/u.r)

theorem rule (j : Nat) (h : j<2) :
    u.program.rules ⟨(2*k+j)%u.program.size,Nat.mod_lt _ u.program.positive⟩=
      u.append k (decide (j=0)) := by
  simp only [program]
  rw [Nat.mod_mul_right_mod,Nat.mul_comm 2 u.r,Nat.mod_mul_left_div_self]
  rw [show (2*k+j)/2=k by omega, show (2*k+j)%2=j by omega]
  simp only [append,u.reduce]

theorem tick (i : Nat) (b : Bool) (w : List Bool) :
    CTS.next (u.cfg i (b::w))=u.cfg (i+1)
      (if b then w++u.program.rules ⟨i%u.program.size,Nat.mod_lt _ u.program.positive⟩ else w) := by
  simp only [cfg,CTS.next,Nat.mod_add_mod]

theorem first : u.atStep d 0=u.stage d 0 := by
  simp [atStep,start,iterateSource,initial,stage,cfg,Tape.stateAt]

theorem nextAt :
    u.atStep d (k+1)=CTS.next (u.atStep d k) := by
  have e (s : Config u.program) :
      iterateSource CTS.next s (k+1)=CTS.next (iterateSource CTS.next s k) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih (CTS.next s)
  exact e _

theorem pairStep :
    CTS.next (CTS.next (u.stage d k))=
      if u.ring d k then u.cfg (2*(k+1)) [] else u.stage d (k+1) := by
  have g := u.rule k 0 (by decide)
  simp only [Nat.add_zero] at g
  rw [stage,Bell.Tag.pair,u.tick,g]
  generalize q : u.tape.stateAt d k=e
  simp only [stage,ring,pair,Tape.stateAt,q,show 2*(k+1)=2*k+1+1 by omega]
  cases e
  · rw [if_neg (by decide),u.tick,u.rule k 1 (by decide),if_pos (by decide),List.nil_append]
    unfold append
    rw [show decide (1=0)=false by decide]
    dsimp only
    split <;> rfl
  rw [if_pos rfl,List.singleton_append,u.tick,if_neg (by decide)]
  unfold append
  simp only [decide_true]
  split <;> rfl

theorem reached (h : u.Clear d k) : u.atStep d (2*k)=u.stage d k := by
  induction k with
  | zero => exact u.first d
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,nextAt,nextAt,
      ih (fun i l => h i (by omega)),pairStep,h k (by omega),if_neg (by decide)]

theorem head :
    (u.stage d k).tape.head?=some (u.tape.stateAt d k) ∧
    (CTS.next (u.stage d k)).tape.head?=some (!u.tape.stateAt d k) := by
  unfold stage
  cases u.tape.stateAt d k <;> exact ⟨rfl,rfl⟩

end Source
end Rule30.Penta.Splice.Chime
