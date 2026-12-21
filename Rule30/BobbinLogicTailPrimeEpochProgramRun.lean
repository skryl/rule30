import Rule30.BobbinLogicTailPrimeEpochProgramCode

/-!
All programs share one alignment. Each beat consumes the next
instruction from the returning raw program word. In two- and
four-beat mode the first three data cells also keep the Epoch tag.
Every higher bit evolves under the same physical history.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ruler (frame)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

def pack (a b c : Bool) : Fin 8 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat,by cases a <;> cases b <;> cases c <;> decide⟩

def operand (s : Tape) := pack (s 0) (s 1) (s 2)
def tag (s : Tape) := s 0 ^^ s 1 ^^ s 2
def row (p : Mode) (s : Tape) := source 168 (word p) s
def act (p : Mode) := advance 168 (word p)
def Correct (p : Mode) (s t : Tape) :=
  (t 0,t 1)=perform (op p) (s 0) (s 1) ∧ (keep p=true → tag t=tag s)

theorem bits (s : Tape) : Same 3 s (operand s).val.testBit := by
  have e : ∀a b c : Bool, let z := (pack a b c).val
      a=z.testBit 0 ∧ b=z.testBit 1 ∧ c=z.testBit 2 := by decide +kernel
  have h := e (s 0) (s 1) (s 2)
  intro j l
  match j with
  | 0 => exact h.1
  | 1 => exact h.2.1
  | 2 => exact h.2.2
  | _+3 => omega

theorem transition (p : Mode) (s : Tape) :
    frame (row p s) 24=row (next p) (act p s) := beat (checked p).1 s

theorem operation (p : Mode) (s : Tape) : Correct p s (act p s) := by
  have l : word p<2^168 := Nat.mod_lt _ (by decide)
  have h := bits s
  have e := action l h
  have q := (checked p).2 (operand s)
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at q
  unfold Correct tag act
  rw [e 0 (by decide),e 1 (by decide),e 2 (by decide),
    h 0 (by decide),h 1 (by decide),h 2 (by decide)]
  refine ⟨Prod.ext q.1.1 q.1.2,?_⟩
  intro k
  rcases q.2 with f | f
  · rw [k] at f;contradiction
  exact f

def stage (p : Mode) : Nat → Mode
  | 0 => p
  | i+1 => next (stage p i)

def data (p : Mode) (s : Tape) : Nat → Tape
  | 0 => s
  | i+1 => act (stage p i) (data p s i)

def actual (p : Mode) (s : Tape) (i : Nat) := register 168 (row p s) (24*i)

theorem forever (p : Mode) (s : Tape) (i : Nat) :
    frame (row p s) (24*i)=row (stage p i) (data p s i) := by
  induction i with
  | zero => rw [Nat.mul_zero,Ruler.origin];rfl
  | succ i ih => rw [Nat.mul_succ,Ruler.add,ih,transition,stage,data]

theorem registerAt (p : Mode) (s : Tape) (i : Nat) :
    actual p s i=data p s i := by
  rw [actual,register,forever,row,source,
    (Grid.Revisit.Visit.Quad.Pulse.Beat.Toggle.installed _).2,tape,Rec.tail]

theorem raw (p : Mode) (s : Tape) (i j : Nat) :
    actual p s i j=Rule30.run (row p s) (24*i) (↑(24*i:Nat)-↑(168+j:Nat)) :=
  cell _ _ _ _

/-- The current physical operands determine the next ones. -/
theorem execute (p : Mode) (s : Tape) (i : Nat) :
    Correct (stage p i) (actual p s i) (actual p s (i+1)) := by
  rw [registerAt,registerAt,data]
  exact operation _ _

theorem returns (p : Mode) : stage p 8=p := by
  cases p <;> decide +revert +kernel

theorem repeats (p : Mode) (j : Nat) : stage p (j+8)=stage p j := by
  induction j with
  | zero => exact returns p
  | succ j ih => rw [Nat.succ_add,stage,ih,stage]

theorem residue (p : Mode) (j : Nat) : stage p j=stage p (j%8) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j<8
    · rw [Nat.mod_eq_of_lt l]
    rw [Nat.mod_eq_sub_mod (by omega : 8≤j),←ih (j-8) (by omega),←repeats p (j-8),
      Nat.sub_add_cancel (by omega : 8≤j)]

/-- The two requested operations may be chosen independently. -/
theorem pairAt (k : Fin 64) (i : Nat) :
    op (stage (.pair k) i)=(if i%2=0 then k.val%8 else k.val/8) ∧
    keep (stage (.pair k) i)=true := by
  have e : ∀ (k : Fin 64) (u : Fin 8),
      op (stage (.pair k) u.val)=(if u.val%2=0 then k.val%8 else k.val/8) ∧
      keep (stage (.pair k) u.val)=true := by decide +kernel
  rw [residue,←show i%8%2=i%2 by omega]
  exact e k ⟨i%8,by omega⟩

theorem fourAt (k : Fin 16) (i : Nat) :
    op (stage (.four k) i)=(if k.val.testBit (i%4) then 6 else 3) ∧
    keep (stage (.four k) i)=true := by
  have e : ∀ (k : Fin 16) (u : Fin 8),
      op (stage (.four k) u.val)=(if k.val.testBit (u.val%4) then 6 else 3) ∧
      keep (stage (.four k) u.val)=true := by decide +kernel
  rw [residue,←show i%8%4=i%4 by omega]
  exact e k ⟨i%8,by omega⟩

theorem eightAt (k : Fin 256) (i : Nat) :
    op (stage (.eight k) i)=(if k.val.testBit (i%8) then 6 else 5) := by
  have e : ∀ (k : Fin 256) (u : Fin 8),
      op (stage (.eight k) u.val)=(if k.val.testBit u.val then 6 else 5) := by
    decide +kernel
  rw [residue]
  exact e k ⟨i%8,by omega⟩

theorem noncommuting (a b : Bool) (u : Fin 2) :
    let k := if u.val=0 then 3 else 5
    let p := perform k a b
    let q := perform 6 a b
    let r := perform k q.1 q.2
    let s := perform 6 p.1 p.2
    r.1=s.1 ∧ r.2=(!s.2) := by
  decide +revert +kernel

end Field.Pair.Prime.Epoch.Half.Memory.Program
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
