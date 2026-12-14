import Rule30.NorDual

/-!
A stream of two-command updates. Every stage includes a Hold
packet for the update, then one packet for a programmed Boolean
operation. The output of this operation chooses the next update.
-/
namespace Rule30.NorDual
open Forward
open NorPacket (at10 at37)

def expand (p : Program) : Program := fun k =>
  if k%2 = 0 then (12,false) else p (k/2)

def codes (p : Program) (k : Nat) : Nat → Op :=
  fun i => compile (expand p) (i+2*k)

theorem head (p : Program) (k : Nat) : codes p k 0 = 2 := by
  simp only [codes,compile,expand,if_pos (show (0+2*k)%2=0 by omega)]
  decide

theorem operation (p : Program) (k : Nat) (x : Bool) :
    act (codes p k 1) x = value (p k).1 x (p k).2 := by
  simp only [codes,compile,expand,if_neg (show ¬(1+2*k)%2=0 by omega),
    show (1+2*k)/2=k by omega,table]

def site (k : Nat) : Int := -288*(k:Int)
def tick (k : Nat) := 624*k

/-- Raw command addresses before, during and after the write. -/
def right (k : Nat) : Int := -912*(k:Int)-306
def left (k : Nat) : Int := -912*(k:Int)-320

theorem geometry (k : Nat) :
    right k + ↑(tick k+210:Nat) = site k-96 ∧
    left k + ↑(tick k+210:Nat) = site k-110 ∧
    right k + ↑(tick k+215:Nat) = site k-91 ∧
    left k + ↑(tick k+215:Nat) = site k-105 := by
  unfold site tick right left;omega

structure Machine where
  program : Program
  initial : Bool
  flipA : Nat → Bool
  flipB : Nat → Bool
  y : Nat → Bool
  z : Nat → Bool

def ordinary (p : Program) (s : Bool) : Machine :=
  ⟨p,s,fun _ => false,fun _ => false,fun _ => false,fun _ => false⟩

namespace Machine
variable (m : Machine)

def reg : Nat → Bool
  | 0 => m.initial
  | k+1 => value (m.program k).1
      (carry (reg k ^^ m.flipA k ^^ m.flipB k) (m.z k)) (m.program k).2

def a (k : Nat) := m.reg k ^^ m.flipA k
def b (k : Nat) := m.a k ^^ m.flipB k

def entry : Nat → Row
  | 0 => seed (expand m.program) m.initial
  | k+1 => run (loaded (entry k) (site k) (m.a k) (m.b k) (m.y k) (m.z k)) 414

def first (k : Nat) := at10 (m.entry k) (site k) (m.a k)
def second (k : Nat) := at37 (m.entry k) (site k) (m.a k) (m.b k)
def targets (k : Nat) :=
  loaded (m.entry k) (site k) (m.a k) (m.b k) (m.y k) (m.z k)

theorem ready (k : Nat) :
    Ready (m.entry k) (site k) (m.reg k) (codes m.program k) := by
  induction k with
  | zero =>
    simpa [entry,site,reg,codes] using initialized (expand m.program) m.initial
  | succ k ih =>
    have g := Forward.next (complete ih (head _ _) (m.a k) (m.b k) (m.y k) (m.z k))
    rw [← run_add,show 102+312=414 by decide,show site k-144-144=site (k+1) by unfold site;omega,
      Nat.zero_add,operation] at g
    have eq : (fun i => codes m.program k (i+1+1)) = codes m.program (k+1) := by
      funext i
      simp only [codes,show i+1+1+2*k=i+2*(k+1) by omega]
    rw [eq] at g
    exact g

theorem source (k : Nat) :
    let i := site k
    NorSweep.Gate (run (m.entry k) 9) (i-4) (!m.reg k) false ∧
    run (m.entry k) 10 (i-4) = m.reg k ∧ m.first k (i-4) = m.a k ∧
    NorSweep.Gate (run (m.first k) 26) (i-18) (!m.a k) false ∧
    run (m.first k) 27 (i-18) = m.a k ∧ m.second k (i-18) = m.b k := by
  have v := m.ready k
  have u := NorPacket.first v
  have w := NorPacket.second v (m.a k)
  have g := NorPacket.checks v (m.a k) (m.b k)
  exact ⟨u.1,u.2,g.1.2.1,w.1,w.2,g.2.2.1⟩

/-- Each update uses the literal second NOR answer. The two
old commands may be supplied independently. Exactly one toggles. -/
theorem route (k : Nat) :
    let i := site k
    let v := m.targets k
    let b := m.second k (i-18)
    v (i-96) = m.y k ∧ v (i-110) = m.z k ∧
    NorSweep.Gate (run v 5) (i-91) (m.y k ^^ !b) false ∧
    NorSweep.Gate (run v 5) (i-105) (m.z k ^^ b) false ∧
    run v 6 (i-91) = (m.y k ^^ b) ∧ run v 6 (i-105) = !(m.z k ^^ b) ∧
    run v 102 (i-144) = carry b (m.z k) ∧
    m.entry (k+1) (site (k+1)) =
      value (m.program k).1 (carry b (m.z k)) (m.program k).2 := by
  have h := m.ready k
  have q := commands (m.entry k) (site k) (m.a k) (m.b k) (m.y k) (m.z k)
  have g := read h (head _ _) (m.a k) (m.b k) (m.y k) (m.z k)
  have e := answers h (head _ _) (m.a k) (m.b k) (m.y k) (m.z k)
  dsimp only
  rw [(m.source k).2.2.2.2.2]
  exact ⟨q.1,q.2,g.1,g.2,e.1,e.2,Forward.read (complete h (head _ _) _ _ _ _),
    Forward.read (m.ready (k+1))⟩

/-- A literal output of the previous packet controls both
next command addresses via the two NOR answers of this packet. -/
theorem repeatable (k : Nat) :
    let i := site (k+1)
    let v := run (m.targets (k+1)) 5
    let x := run (m.targets k) 414 i
    let b := x ^^ m.flipA (k+1) ^^ m.flipB (k+1)
    NorSweep.Gate v (i-91) (m.y (k+1) ^^ !b) false ∧
    NorSweep.Gate v (i-105) (m.z (k+1) ^^ b) false := by
  have q := m.route (k+1)
  dsimp only at q
  rw [(m.source (k+1)).2.2.2.2.2] at q
  dsimp only
  change NorSweep.Gate _ _ (m.y (k+1) ^^ !(m.entry (k+1) _ ^^ _ ^^ _)) _ ∧
    NorSweep.Gate _ _ (m.z (k+1) ^^ (m.entry (k+1) _ ^^ _ ^^ _)) _
  rw [Forward.read (m.ready _)]
  exact ⟨q.2.2.1,q.2.2.2.1⟩

end Machine

theorem unedited (p : Program) (s : Bool) (k : Nat) :
    (ordinary p s).targets k = run ((ordinary p s).entry k) 210 := by
  let m := ordinary p s
  have h := m.ready k
  have a : m.a k = m.reg k := by simp [m,ordinary,Machine.a]
  have b : m.b k = m.reg k := by simp [m,ordinary,Machine.b,Machine.a]
  change loaded (m.entry k) _ (m.a k) (m.b k) false false = _
  rw [fixed h (head _ _),prepared,a,b,NorPacket.unchanged37 h,NorPacket.unchanged10 h,
    ← run_add,← run_add]

theorem actual (p : Program) (s : Bool) (k : Nat) :
    (ordinary p s).entry k = run (seed (expand p) s) (tick k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change run ((ordinary p s).targets k) 414 = _
    rw [unedited,ih,← run_add,← run_add,show tick k+210+414=tick (k+1) by unfold tick;omega]

theorem computed (p : Program) (s : Bool) (k : Nat) :
    (ordinary p s).reg k = eval p s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.reg,ih,eval]
    simp [ordinary,carry]

/-- An infinite chain of selectors, paired writes and simultaneous
NOR reads on the unedited orbit. -/
theorem autonomous (p : Program) (s : Bool) (k : Nat) :
    let r := seed (expand p) s
    let i := site k
    let t := tick k
    let b := run r (t+37) (i-18)
    NorSweep.Gate (run r (t+36)) (i-18) (!eval p s k) false ∧
    b = eval p s k ∧
    run r (t+210) (i-96) = false ∧ run r (t+210) (i-110) = false ∧
    NorSweep.Gate (run r (t+215)) (i-91) (!b) false ∧
    NorSweep.Gate (run r (t+215)) (i-105) b false ∧
    run r (t+216) (i-91) = b ∧ run r (t+216) (i-105) = !b ∧
    run r (t+624) (i-288) = value (p k).1 b (p k).2 := by
  have h := (ordinary p s).ready k
  rw [actual,computed] at h
  obtain ⟨_,_,_,_,g,l,_⟩ := NorPacket.autonomous h
  rw [← run_add] at g l
  have q := (ordinary p s).route k
  dsimp only at q
  rw [((ordinary p s).source k).2.2.2.2.2,unedited,actual,actual,← run_add,
    ← run_add,← run_add,← run_add,show tick (k+1)=tick k+624 by unfold tick;omega,
    show site (k+1)=site k-288 by unfold site;omega] at q
  simp only [Machine.b,Machine.a,computed] at q
  simp only [carry,ordinary,Bool.xor_false,Bool.false_xor,
    Bool.not_false,Bool.and_true] at q
  dsimp only
  rw [l]
  exact ⟨g,rfl,q.1,q.2.1,q.2.2.1,q.2.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.2.2.2.2.2.2.2⟩

end Rule30.NorDual
