import Rule30.NorTraverse

/-!
A dynamic chain of selectors. In one unedited orbit each new
selector is a programmed Boolean function of the preceding second
NOR answer and the next input bit. For the causal tests, either
or both NOR answers may be flipped at every instruction boundary.
-/
namespace Rule30.NorPacket
open Forward

def index (k : Nat) : Int := -144*(k:Int)
def clock (k : Nat) := 312*k

/-- Raw command addresses in the frame moving right. -/
def rightCmd (k : Nat) : Int := -456*(k:Int)-13
def leftCmd (k : Nat) : Int := -456*(k:Int)-54

theorem geometry (k : Nat) :
    rightCmd k + ↑(clock k) = index k-13 ∧
    leftCmd k + ↑(clock k) = index k-54 ∧
    rightCmd k + ↑(clock k+9:Nat) = index k-4 ∧
    leftCmd k + ↑(clock k+36:Nat) = index k-18 := by
  unfold clock rightCmd leftCmd index
  omega

/-- The two independent Boolean sequences specify changes to the
two actual NOR outputs. They are zero on an unedited orbit. -/
structure Circuit where
  program : Program
  initial : Bool
  flipFirst : Nat → Bool
  flipSecond : Nat → Bool

def ordinary (p : Program) (s : Bool) : Circuit :=
  ⟨p,s,fun _ => false,fun _ => false⟩

namespace Circuit
variable (m : Circuit)

def reg : Nat → Bool
  | 0 => m.initial
  | k+1 => value (m.program k).1 (reg k ^^ m.flipFirst k ^^ m.flipSecond k) (m.program k).2

def a (k : Nat) := m.reg k ^^ m.flipFirst k
def b (k : Nat) := m.a k ^^ m.flipSecond k

def entry : Nat → Row
  | 0 => seed m.program m.initial
  | k+1 => run (at37 (entry k) (index k) (m.a k) (m.b k)) 275

def firstRow (k : Nat) := at10 (m.entry k) (index k) (m.a k)
def secondRow (k : Nat) := at37 (m.entry k) (index k) (m.a k) (m.b k)

theorem invariant (k : Nat) :
    Ready (m.entry k) (index k) (m.reg k) (fun l => compile m.program (l+k)) := by
  induction k with
  | zero =>
    simpa [entry,index,reg] using initialized m.program m.initial
  | succ k ih =>
    have h := complete ih (m.a k) (m.b k)
    simp only [Nat.zero_add,compile,table] at h
    rw [entry,reg,show index (k+1)=index k-144 by unfold index;omega]
    simpa only [compile,a,b,Nat.add_assoc,Nat.add_comm 1 k] using h

/-- Every stage receives a fresh pair and consumes the answer
of the previous programmed instruction as its selector. -/
theorem pair (k : Nat) :
    m.entry k (index k) = m.reg k ∧
    m.entry k (index k-13) = false ∧ m.entry k (index k-54) = true ∧
    NorSweep.Gate (run (m.entry k) 9) (index k-4) (!m.reg k) false ∧
    run (m.entry k) 10 (index k-4) = m.reg k ∧
    m.firstRow k (index k-4) = m.a k ∧
    NorSweep.Gate (run (m.firstRow k) 26) (index k-18) (!m.a k) false ∧
    run (m.firstRow k) 27 (index k-18) = m.a k ∧
    m.secondRow k (index k-18) = m.b k ∧
    m.entry (k+1) (index (k+1)) =
      value (m.program k).1 (m.b k) (m.program k).2 := by
  have h := m.invariant k
  have tests := checks h (m.a k) (m.b k)
  obtain ⟨u,v⟩ := second h (m.a k)
  exact ⟨Forward.read h,(targets h).1,(targets h).2,(first h).1,(first h).2,
    tests.1.2.1,u,v,tests.2.2.1,Forward.read (m.invariant (k+1))⟩

/-- The current answer in each position controls both the next
choice and the initial operand of the next instruction. -/
theorem cascade (k : Nat) :
    let u := m.firstRow k (index k-4)
    let v := m.secondRow k (index k-18)
    let z := value (m.program k).1 v (m.program k).2
    NorSweep.Gate (run (m.firstRow k) 26) (index k-18) (!u) false ∧
    m.entry (k+1) (index (k+1)) = z ∧
    NorSweep.Gate (run (m.entry (k+1)) 9) (index (k+1)-4) (!z) false := by
  have h := m.invariant k
  have tests := checks h (m.a k) (m.b k)
  dsimp only [firstRow,secondRow]
  rw [tests.1.2.1,tests.2.2.1]
  exact ⟨(second h _).1,Forward.read (m.invariant (k+1)),(first (m.invariant (k+1))).1⟩

end Circuit

theorem actual_reg (p : Program) (s : Bool) (k : Nat) :
    (ordinary p s).reg k = eval p s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Circuit.reg,ih,eval];simp [ordinary]

theorem actual_entry (p : Program) (s : Bool) (k : Nat) :
    (ordinary p s).entry k = run (seed p s) (clock k) := by
  let m := ordinary p s
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := m.invariant k
    have aa : m.a k = m.reg k := by simp [m,Circuit.a,ordinary]
    have bb : m.b k = m.reg k := by simp [m,Circuit.b,Circuit.a,ordinary]
    change m.entry (k+1) = _
    rw [Circuit.entry,aa,bb,unchanged37 h,unchanged10 h]
    change m.entry k = _ at ih
    rw [ih,← run_add,← run_add,← run_add]
    congr 1

/-- Actual commands on a single initial row, without any tests.
Their answers become the operands of later instructions, for every k. -/
theorem program (p : Program) (s : Bool) (k : Nat) :
    let r := seed p s
    let i := index k
    let t := clock k
    let x := eval p s k
    run r t (i-13) = false ∧ run r t (i-54) = true ∧
    NorSweep.Gate (run r (t+9)) (i-4) (!x) false ∧ run r (t+10) (i-4) = x ∧
    NorSweep.Gate (run r (t+36)) (i-18) (!x) false ∧ run r (t+37) (i-18) = x ∧
    run r (t+312) (i-144) = value (p k).1 (run r (t+37) (i-18)) (p k).2 := by
  have h := (ordinary p s).invariant k
  rw [actual_entry,actual_reg] at h
  obtain ⟨u,v,g,l,q,r,n⟩ := autonomous h
  rw [← run_add] at g l q r
  have y := Forward.read n
  rw [← run_add] at y
  simp only [Nat.zero_add,ordinary,compile,table] at y
  dsimp only
  rw [r]
  exact ⟨u,v,g,l,q,rfl,y⟩

/-- One fixed periodic left background applies NOT forever after
the supplied finite program. This continues to exchange the two
destinations even if the supplied list is empty. -/
def alternating (xs : List (Forward.Gate × Bool)) : Program :=
  fun k => xs[k]?.getD (3,false)

theorem fixed (xs : List (Forward.Gate × Bool)) (s : Bool) :
    (∀ i < -456*(xs.length:Int), seed (alternating xs) s i =
      (packet 1).testBit (455-(-i-1).toNat%456)) ∧
    ∀ i ≥ 4, seed (alternating xs) s i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ge : xs.length ≤ (-i-1).toNat/456 := by omega
    have ho : compile (alternating xs) ((-i-1).toNat/456) = 1 := by
      rw [compile,alternating,List.getElem?_eq_none ge]
      decide
    simp only [seed,Packet.Machine.initial,hn,if_true,show reader.width=456 by rfl,ho]
    rfl
  intro i hi
  simp only [seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    Plan.Packed.ones_bit,show reader.size=4 by rfl,
    decide_eq_false (show ¬i.toNat<4 by omega),Bool.and_false]

theorem alternating_choice (xs : List (Forward.Gate × Bool)) (s : Bool) (k : Nat)
    (h : xs.length ≤ k) :
    eval (alternating xs) s (k+1) = !eval (alternating xs) s k := by
  have e : alternating xs k = (3,false) := by
    rw [alternating,List.getElem?_eq_none h];rfl
  rw [eval,e]
  exact (show ∀ x, value 3 x false = !x by decide) _

end Rule30.NorPacket
