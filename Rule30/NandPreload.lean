import Rule30.NandTransfer

/-!
An unbounded stream of independently preloaded command pairs.
A single NOR answer chooses which of each pair to toggle.
The two new commands enter two NOR gates on the same tick.
The selector and the first data bit supply a NAND, whose
output controls the next update.
-/
namespace Rule30.NandPair

abbrev Program := Nat → Data

def index (k : Nat) : Int := -154*(k:Int)
def clock (k : Nat) := 312*k
def left (k : Nat) : Int := -466*(k:Int)-251
def right (k : Nat) : Int := -466*(k:Int)-224

theorem geometry (k : Nat) :
    left k + ↑(clock k+155:Nat) = index k-96 ∧
    right k + ↑(clock k+155:Nat) = index k-69 ∧
    left k + ↑(clock k+160:Nat) = index k-91 ∧
    right k + ↑(clock k+160:Nat) = index k-64 := by
  unfold clock left right index;omega

def seed (p : Program) (s : Bool) := reader.initial s p

theorem initialized (p : Program) (s : Bool) : Ready (seed p s) 0 s p :=
  reader.initialized valid _ _

def eval (p : Program) (s : Bool) : Nat → Bool
  | 0 => s
  | k+1 => nand (eval p s k) (p k).1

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
  | k+1 => nand (reg k ^^ m.flipFirst k ^^ m.flipSecond k) (m.program k).1

def a (k : Nat) := m.reg k ^^ m.flipFirst k
def b (k : Nat) := m.a k ^^ m.flipSecond k

def entry : Nat → Row
  | 0 => seed m.program m.initial
  | k+1 => run (at37 (entry k) (index k) (m.a k) (m.b k)) 275

def firstRow (k : Nat) := at10 (m.entry k) (index k) (m.a k)
def secondRow (k : Nat) := at37 (m.entry k) (index k) (m.a k) (m.b k)

theorem invariant (k : Nat) :
    Ready (m.entry k) (index k) (m.reg k) (fun l => m.program (l+k)) := by
  induction k with
  | zero => simpa [entry,index,reg] using initialized m.program m.initial
  | succ k ih =>
    have h := complete ih (m.a k) (m.b k)
    simp only [Nat.zero_add] at h
    rw [entry,reg,show index (k+1)=index k-154 by unfold index;omega]
    simpa only [a,b,Nat.add_assoc,Nat.add_comm 1 k] using h

theorem source (k : Nat) :
    let i := index k
    NorSweep.Gate (run (m.entry k) 9) (i-4) (!m.reg k) false ∧
    run (m.entry k) 10 (i-4) = m.reg k ∧ m.firstRow k (i-4) = m.a k ∧
    NorSweep.Gate (run (m.firstRow k) 26) (i-18) (!m.a k) false ∧
    run (m.firstRow k) 27 (i-18) = m.a k ∧ m.secondRow k (i-18) = m.b k := by
  have u := first (m.invariant k)
  have v := second (m.invariant k) (m.a k)
  exact ⟨u.1,u.2,by simp [firstRow,at10,Forward.put],v.1,v.2,
    by simp [secondRow,at37,Forward.put]⟩

/-- Independent choices of both data bits at every stage.
The source answers can also be changed at every stage. -/
theorem pair (k : Nat) :
    let i := index k
    let y := (m.program k).1
    let z := (m.program k).2
    let r := m.secondRow k
    let b := r (i-18)
    run r 118 (i-96) = y ∧ run r 118 (i-69) = z ∧
    NorSweep.Gate (run r 123) (i-91) (y ^^ !b) false ∧
    NorSweep.Gate (run r 123) (i-64) (z ^^ b) false ∧
    run r 124 (i-91) = (y ^^ b) ∧ run r 124 (i-64) = !(z ^^ b) ∧
    m.entry (k+1) (index (k+1)) = nand b y := by
  have h := m.invariant k
  have u := preloaded h (m.a k) (m.b k)
  have v := selected h (m.a k) (m.b k)
  simp only [Nat.zero_add] at u v
  dsimp only
  rw [(m.source k).2.2.2.2.2]
  exact ⟨u.1,u.2,v.1,v.2.1,v.2.2.1,v.2.2.2,read (m.invariant (k+1))⟩

theorem next_choice (k : Nat) :
    let b := m.secondRow k (index k-18)
    let x := nand b (m.program k).1
    let f := x ^^ m.flipFirst (k+1) ^^ m.flipSecond (k+1)
    let r := run (m.secondRow (k+1)) 123
    NorSweep.Gate r (index (k+1)-91) ((m.program (k+1)).1 ^^ !f) false ∧
    NorSweep.Gate r (index (k+1)-64) ((m.program (k+1)).2 ^^ f) false := by
  have a := m.pair (k+1)
  dsimp only at a
  rw [(m.source (k+1)).2.2.2.2.2] at a
  dsimp only
  rw [(m.source k).2.2.2.2.2]
  exact ⟨a.2.2.1,a.2.2.2.1⟩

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

theorem actual_ready (p : Program) (s : Bool) (k : Nat) :
    Ready (run (seed p s) (clock k)) (index k) (eval p s k) (fun l => p (l+k)) := by
  have a := (ordinary p s).invariant k
  rw [actual_entry,actual_reg] at a
  exact a

/-- The only input to this computation is the initial row. -/
theorem program (p : Program) (s : Bool) (k : Nat) :
    let r := seed p s
    let t := clock k
    let i := index k
    let b := run r (t+37) (i-18)
    let y := (p k).1
    let z := (p k).2
    NorSweep.Gate (run r (t+36)) (i-18) (!eval p s k) false ∧ b = eval p s k ∧
    run r (t+155) (i-96) = y ∧ run r (t+155) (i-69) = z ∧
    NorSweep.Gate (run r (t+160)) (i-91) (y ^^ !b) false ∧
    NorSweep.Gate (run r (t+160)) (i-64) (z ^^ b) false ∧
    run r (t+161) (i-91) = (y ^^ b) ∧ run r (t+161) (i-64) = !(z ^^ b) ∧
    run r (t+312) (i-154) = nand b y := by
  obtain ⟨_,_,g,u,v,w,c,d,e,f,h⟩ := autonomous (actual_ready p s k)
  have z := read h
  simp only [← run_add,Nat.zero_add] at g u v w c d e f z
  dsimp only
  rw [u]
  exact ⟨g,rfl,v,w,c,d,e,f,z⟩

def finite (xs : List Data) : Program := fun k => xs[k]?.getD (true,false)

theorem fixed (xs : List Data) (s : Bool) :
    (∀ i < -466*(xs.length:Int), seed (finite xs) s i =
      (packet (true,false)).testBit (465-(-i-1).toNat%466)) ∧
    ∀ i ≥ 4, seed (finite xs) s i = false := by
  constructor
  · intro i hi
    have hn : i < 0 := by omega
    have ge : xs.length ≤ (-i-1).toNat/466 := by omega
    have ho : finite xs ((-i-1).toNat/466) = (true,false) := by
      rw [finite,List.getElem?_eq_none ge];rfl
    simp only [seed,Packet.Machine.initial,hn,if_true,show reader.width=466 by rfl,ho]
    rfl
  intro i hi
  simp only [seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    Plan.Packed.ones_bit,show reader.size=4 by rfl,
    decide_eq_false (show ¬i.toNat<4 by omega),Bool.and_false]

theorem alternating (xs : List Data) (s : Bool) (k : Nat) (h : xs.length ≤ k) :
    eval (finite xs) s (k+1) = !eval (finite xs) s k := by
  have e : finite xs k = (true,false) := by rw [finite,List.getElem?_eq_none h];rfl
  rw [eval,e]
  simp [nand]

end Rule30.NandPair
