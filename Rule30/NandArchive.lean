import Rule30.NandPreload

/-!
The preloaded command pairs are retained at distinct addresses.
All selected pairs execute their two NOR reads simultaneously on
one sequence of clocks, even under continuing source changes.
-/
namespace Rule30.NandPair
set_option maxRecDepth 18000
open Pulse BlockReturn
open NorPacket (relative shifted glue)

structure Pair (r : Row) (k : Nat) (b y z : Bool) : Prop where
  old1 : r (left k) = y
  old2 : r (right k) = z
  new1 : NorSweep.Gate (cell r 5) (left k) (y ^^ !b) false
  new2 : NorSweep.Gate (cell r 5) (right k) (z ^^ b) false

theorem Pair.answers {r : Row} {k : Nat} {b y z : Bool} (h : Pair r k b y z) :
    cell r 6 (left k-1) = (y ^^ b) ∧ cell r 6 (right k-1) = !(z ^^ b) := by
  have u := h.new1.result
  have v := h.new2.result
  rw [← Writeback.step_rows] at u v
  simp only [NorSweep.nor,Bool.or_false,
    show (!(y ^^ !b))=(y ^^ b) by cases y <;> cases b <;> decide] at u v
  exact ⟨u,v⟩

theorem Pair.agree {r s : Row} {k : Nat} {b y z : Bool} (h : Pair r k b y z)
    (e : Above (left k-1) s r) : Pair s k b y z := by
  have le : left k < right k := by unfold left right;omega
  have a := e.after 5
  exact ⟨(e _ (by omega)).trans h.old1,(e _ (by omega)).trans h.old2,
    ⟨(a _ (by omega)).trans h.new1.high,(a _ (by omega)).trans h.new1.op,
      (a _ (by omega)).trans h.new1.data⟩,
    ⟨(a _ (by omega)).trans h.new2.high,(a _ (by omega)).trans h.new2.op,
      (a _ (by omega)).trans h.new2.data⟩⟩

variable {k n : Nat}

def period (r : Nat) := delay 3 (252+466*r)
def pick : Nat → Nat
  | 0 => 0
  | n+1 => pick n + period (pick n)

theorem pick_lt (h : k < n) : pick k < pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have pos : 0 < period (pick n) := Nat.two_pow_pos _
    rw [pick]
    by_cases eq : k=n
    · rw [eq];omega
    have := ih (by omega)
    omega

theorem pick_mono (h : k ≤ n) : pick k ≤ pick n := by
  rcases Nat.eq_or_lt_of_le h with eq|lt
  · rw [eq];omega
  exact Nat.le_of_lt (pick_lt lt)

theorem aligned (h : k ≤ n) : period (pick k) ∣ 312*(pick n-pick k) := by
  induction n with
  | zero => rw [show k=0 by omega];simp
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq];simp
    have le : k ≤ n := by omega
    have mon := pick_mono le
    have d : period (pick k) ∣ period (pick n) :=
      Nat.pow_dvd_pow 2 (by omega : 3+(252+466*pick k) ≤ 3+(252+466*pick n))
    rw [show pick (n+1)-pick k=pick n-pick k+period (pick n) by rw [pick];omega,Nat.mul_add]
    exact Nat.dvd_add (ih le) (Nat.dvd_mul_left_of_dvd d _)

namespace Circuit
variable (m : Circuit)

def targets (k : Nat) := run (m.secondRow k) 118

def snap (k : Nat) := relative (m.targets k) (clock k+155)

theorem local_pair (k : Nat) : Pair (m.snap k) k (m.b k) ((m.program k).1) ((m.program k).2) := by
  obtain ⟨u,v,g,h,_⟩ := m.pair k
  rw [(m.source k).2.2.2.2.2,show (123:Nat)=118+5 by decide,run_add] at g h
  obtain ⟨a,b,c,d⟩ := geometry k
  constructor
  · rw [snap,relative,a];exact u
  · rw [snap,relative,b];exact v
  · rw [snap,← shifted]
    constructor <;> rw [relative]
    · rw [show left k-1+↑(clock k+155+5:Nat)=index k-91-1 by omega];exact g.high
    · rw [show left k+↑(clock k+155+5:Nat)=index k-91 by omega];exact g.op
    rw [show left k+1+↑(clock k+155+5:Nat)=index k-91+1 by omega];exact g.data
  rw [snap,← shifted]
  constructor <;> rw [relative]
  · rw [show right k-1+↑(clock k+155+5:Nat)=index k-64-1 by omega];exact h.high
  · rw [show right k+↑(clock k+155+5:Nat)=index k-64 by omega];exact h.op
  rw [show right k+1+↑(clock k+155+5:Nat)=index k-64+1 by omega];exact h.data

private theorem separated (k : Nat) {p : Int} (lt : -466*(k:Int)-14 < p) :
    Above p (m.snap k) (cell (relative (m.entry k) (clock k)) 155) := by
  have a : Above p (relative (m.firstRow k) (clock k+10)) (cell (relative (m.entry k) (clock k)) 10) := by
    rw [← shifted]
    intro i hi
    rw [relative,firstRow,at10,Forward.put,if_neg (by unfold clock index;omega)]
    rfl
  have b : Above p (relative (m.secondRow k) (clock k+37))
      (cell (relative (m.firstRow k) (clock k+10)) 27) := by
    rw [← shifted]
    intro i hi
    rw [relative,secondRow,at37,Forward.put,if_neg (by unfold clock index;omega)]
    rfl
  have c : Above p (m.snap k) (cell (relative (m.secondRow k) (clock k+37)) 118) := by
    rw [← shifted]
    intro i hi
    rfl
  exact glue (glue a b) c

theorem next (k : Nat) : Above (left k-1) (m.snap (k+1)) (cell (m.snap k) 312) := by
  have z := m.separated (k+1) (p:=left k-1) (by unfold left;omega)
  rw [show clock (k+1)=clock k+155+157 by unfold clock;omega,
    show m.entry (k+1)=run (m.targets k) 157 by rw [targets,← run_add];rfl,shifted,← Writeback.step_rows] at z
  exact z

theorem compatible {k n : Nat} (le : k ≤ n) :
    Above (left k-1) (m.snap n) (cell (m.snap k) (312*(n-k))) := by
  induction n with
  | zero =>
    rw [show k=0 by omega]
    intro i _;simp
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq];intro i _;simp
    have bound : left n ≤ left k := by unfold left;omega
    rw [show 312*(n+1-k)=312*(n-k)+312 by omega]
    exact glue (ih (by omega)) (fun i hi => m.next n _ (by omega))

theorem blank (k : Nat) : Blank (m.snap k) (3:Nat) := by
  have start : Blank (relative (m.entry 0) (clock 0)) (3:Nat) := by
    intro i hi
    simp [clock,relative,entry,seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),
      Nat.testBit_and,Plan.Packed.ones_bit,show reader.size=4 by rfl,
      show ¬i.toNat<4 by omega]
  induction k with
  | zero =>
    intro i hi
    exact (m.separated 0 (p:=0) (by decide) i (by omega)).trans (front start 155 _ hi)
  | succ k ih =>
    intro i hi
    exact (m.next k i (by unfold left;omega)).trans (front ih 312 _ hi)

theorem returned {k n : Nat} (le : k ≤ n) :
    Above (left (pick k)-1) (m.snap (pick n)) (m.snap (pick k)) := by
  have own (r : Nat) :
      Above (left (pick k)-1) (cell (m.snap (pick k)) (period (pick k)*r)) (m.snap (pick k)) := by
    intro j hj
    have lo : -(↑(252+466*pick k:Nat):Int) ≤ j := by unfold left at hj;omega
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,period,periodic (m.blank _) _ _ _ lo]
      exact ih
  have e := aligned le
  obtain ⟨r,eq⟩ := e
  have g := m.compatible (pick_mono le)
  rw [eq] at g
  exact fun j hj => (g _ hj).trans (own r _ hj)

/-- At every common visit all selected pairs present the original
data and reenact both NOR reads in the same five ticks. -/
theorem simultaneous {k n : Nat} (le : k ≤ n) :
    Pair (m.snap (pick n)) (pick k) (m.b (pick k)) ((m.program (pick k)).1) ((m.program (pick k)).2) :=
  (m.local_pair _).agree (m.returned le)

end Circuit

theorem growing (p : Program) (s : Bool) {k n : Nat} (le : k ≤ n) :
    Pair (cell (seed p s) (clock (pick n)+155)) (pick k)
      (eval p s (pick k)) (p (pick k)).1 (p (pick k)).2 := by
  have h := (ordinary p s).simultaneous le
  have w := (ordinary p s).invariant (pick n)
  have a : (ordinary p s).a (pick n) = (ordinary p s).reg (pick n) := by
    simp [Circuit.a,ordinary]
  have b : (ordinary p s).b (pick n) = (ordinary p s).reg (pick n) := by
    simp [Circuit.b,Circuit.a,ordinary]
  rw [Circuit.snap,Circuit.targets,Circuit.secondRow,a,b,unchanged37 w,unchanged10 w,
    actual_entry,← run_add,← run_add,← run_add,Circuit.b,Circuit.a,actual_reg] at h
  simp only [ordinary,Bool.xor_false] at h
  exact h

end Rule30.NandPair
