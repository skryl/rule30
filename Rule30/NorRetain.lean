import Rule30.NorSelect

/-!
Retain every chosen pair, including the two NOR gates, on
one common schedule. This holds after arbitrary independent
diagnostic changes at all stages of the program.
-/
namespace Rule30.NorDual
set_option maxRecDepth 18000
open Pulse BlockReturn
open NorPacket (relative shifted glue period pick)

structure Pair (r : Row) (k : Nat) (b y z : Bool) : Prop where
  oldR : r (right k) = y
  oldL : r (left k) = z
  newR : NorSweep.Gate (cell r 5) (right k) (y ^^ !b) false
  newL : NorSweep.Gate (cell r 5) (left k) (z ^^ b) false

theorem Pair.answers {r : Row} {k : Nat} {b y z : Bool} (h : Pair r k b y z) :
    cell r 6 (right k-1) = (y ^^ b) ∧ cell r 6 (left k-1) = !(z ^^ b) := by
  have u := h.newR.result
  have v := h.newL.result
  rw [← Writeback.step_rows] at u v
  simp only [NorSweep.nor,Bool.or_false,
    show (!(y ^^ !b))=(y ^^ b) by cases y <;> cases b <;> decide] at u v
  exact ⟨u,v⟩

theorem Pair.agree {r s : Row} {k : Nat} {b y z : Bool} (h : Pair r k b y z)
    (e : Above (left k-1) s r) : Pair s k b y z := by
  have le : left k < right k := by unfold left right;omega
  have a := e.after 5
  exact ⟨(e _ (by omega)).trans h.oldR,(e _ (by omega)).trans h.oldL,
    ⟨(a _ (by omega)).trans h.newR.high,(a _ (by omega)).trans h.newR.op,
      (a _ (by omega)).trans h.newR.data⟩,
    ⟨(a _ (by omega)).trans h.newL.high,(a _ (by omega)).trans h.newL.op,
      (a _ (by omega)).trans h.newL.data⟩⟩

namespace Machine
variable (m : Machine)

def snap (k : Nat) := relative (m.targets k) (tick k+210)

theorem local_pair (k : Nat) : Pair (m.snap k) k (m.b k) (m.y k) (m.z k) := by
  obtain ⟨u,v,g,h,_⟩ := m.route k
  rw [(m.source k).2.2.2.2.2] at g h
  obtain ⟨a,b,c,d⟩ := geometry k
  constructor
  · rw [snap,relative,a];exact u
  · rw [snap,relative,b];exact v
  · rw [snap,← shifted]
    constructor <;> rw [relative]
    · rw [show right k-1+↑(tick k+210+5:Nat)=site k-91-1 by omega];exact g.high
    · rw [show right k+↑(tick k+210+5:Nat)=site k-91 by omega];exact g.op
    rw [show right k+1+↑(tick k+210+5:Nat)=site k-91+1 by omega];exact g.data
  rw [snap,← shifted]
  constructor <;> rw [relative]
  · rw [show left k-1+↑(tick k+210+5:Nat)=site k-105-1 by omega];exact h.high
  · rw [show left k+↑(tick k+210+5:Nat)=site k-105 by omega];exact h.op
  rw [show left k+1+↑(tick k+210+5:Nat)=site k-105+1 by omega];exact h.data

private theorem separated (k : Nat) {p : Int} (lt : -912*(k:Int)-14 < p) :
    Above p (m.snap k) (cell (relative (m.entry k) (tick k)) 210) := by
  have a : Above p (relative (m.first k) (tick k+10)) (cell (relative (m.entry k) (tick k)) 10) := by
    rw [← shifted]
    intro i hi
    rw [relative,first,NorPacket.at10,Forward.put,if_neg (by unfold tick site;omega)]
    rfl
  have b : Above p (relative (m.second k) (tick k+37))
      (cell (relative (m.first k) (tick k+10)) 27) := by
    rw [← shifted]
    intro i hi
    rw [relative,second,NorPacket.at37,Forward.put,if_neg (by unfold tick site;omega)]
    rfl
  have c : Above p (m.snap k) (cell (relative (m.second k) (tick k+37)) 173) := by
    rw [← shifted]
    intro i hi
    rw [snap,relative,targets,loaded,load,Forward.put,if_neg (by unfold tick site;omega),
      Forward.put,if_neg (by unfold tick site;omega)]
    rfl
  exact glue (glue a b) c

theorem next (k : Nat) : Above (left k-1) (m.snap (k+1)) (cell (m.snap k) 624) := by
  have z := m.separated (k+1) (p:=left k-1) (by unfold left;omega)
  rw [show tick (k+1)=tick k+210+414 by unfold tick;omega,
    show m.entry (k+1)=run (m.targets k) 414 by rfl,shifted,← Writeback.step_rows] at z
  exact z

theorem compatible {k n : Nat} (le : k ≤ n) :
    Above (left k-1) (m.snap n) (cell (m.snap k) (624*(n-k))) := by
  induction n with
  | zero =>
    rw [show k=0 by omega]
    intro i _;simp
  | succ n ih =>
    by_cases eq : k=n+1
    · rw [eq];intro i _;simp
    have bound : left n ≤ left k := by unfold left;omega
    rw [show 624*(n+1-k)=624*(n-k)+624 by omega]
    exact glue (ih (by omega)) (fun i hi => m.next n _ (by omega))

theorem blank (k : Nat) : Blank (m.snap k) (3:Nat) := by
  have start : Blank (relative (m.entry 0) (tick 0)) (3:Nat) := by
    intro i hi
    simp [tick,relative,entry,Forward.seed,Packet.Machine.initial,if_neg (by omega : ¬i<0),
      Nat.testBit_and,Plan.Packed.ones_bit,show Forward.reader.size=4 by rfl,
      show ¬i.toNat<4 by omega]
  induction k with
  | zero =>
    intro i hi
    exact (m.separated 0 (p:=0) (by decide) i (by omega)).trans (front start 210 _ hi)
  | succ k ih =>
    intro i hi
    exact (m.next k i (by unfold left;omega)).trans (front ih 624 _ hi)

theorem returned {k n : Nat} (le : k ≤ n) :
    Above (left (pick k)-1) (m.snap (pick n)) (m.snap (pick k)) := by
  have own (r : Nat) :
      Above (left (pick k)-1) (cell (m.snap (pick k)) (period (pick k)*r)) (m.snap (pick k)) := by
    intro j hj
    have lo : -(↑(512+912*pick k:Nat):Int) ≤ j := by unfold left at hj;omega
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,period,periodic (m.blank _) _ _ _ lo]
      exact ih
  have e : period (pick k) ∣ 624*(pick n-pick k) := by
    have w := NorPacket.aligned false le
    unfold NorPacket.visit NorPacket.slot at w
    rw [show 624*(pick n-pick k)=312*(2*pick n+false.toNat-(2*pick k+false.toNat)) by omega]
    exact w
  obtain ⟨r,eq⟩ := e
  have g := m.compatible (NorPacket.pick_mono le)
  rw [eq] at g
  exact fun j hj => (g _ hj).trans (own r _ hj)

/-- At every common visit all selected pairs present the original
data and reenact both NOR reads in the same five ticks. -/
theorem simultaneous {k n : Nat} (le : k ≤ n) :
    Pair (m.snap (pick n)) (pick k) (m.b (pick k)) (m.y (pick k)) (m.z (pick k)) :=
  (m.local_pair _).agree (m.returned le)

end Machine

theorem growing (p : Forward.Program) (s : Bool) {k n : Nat} (le : k ≤ n) :
    Pair (cell (Forward.seed (expand p) s) (tick (pick n)+210)) (pick k)
      (Forward.eval p s (pick k)) false false := by
  have h := (ordinary p s).simultaneous le
  rw [Machine.snap,unedited,actual,← run_add,Machine.b,Machine.a,computed] at h
  simp only [ordinary,Bool.xor_false] at h
  exact h

end Rule30.NorDual
