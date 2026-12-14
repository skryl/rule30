import Rule30.NandFuseTransfer

/-!
An infinite sequence of 324-tick instructions. The same row supplies
all the read times. Each next NOR selector uses the previous NAND.
-/
namespace Rule30.NandFuse
open Pulse Packet
open NandPair (nand)

def index (i : Nat) : Int := -174*(i:Int)
def clock (i : Nat) := 324*i
def left (i : Nat) : Int := -498*(i:Int)-393
def seed (p : Program) (s : Bool) := reader.initial s p

def reg (p : Program) (s : Bool) : Nat → Bool
  | 0 => s
  | i+1 => nand (reg p s i) (p i).2

theorem blank (p : Program) (s : Bool) : Blank (seed p s) (3:Nat) := by
  intro i hi
  simp [seed,Machine.initial,if_neg (by omega : ¬i<0),Nat.testBit_and,
    Plan.Packed.ones_bit,show reader.size=4 by rfl,show ¬i.toNat<4 by omega]

theorem ready (p : Program) (s : Bool) (i : Nat) :
    Ready (run (seed p s) (clock i)) (index i) (reg p s i) (fun k => p (k+i)) := by
  induction i with
  | zero =>
    simp only [clock,Nat.mul_zero,run,index,Int.natCast_zero,Int.mul_zero,reg,Nat.add_zero]
    exact reader.initialized valid s p
  | succ i ih =>
    have g := advance ih
    rw [← run_add] at g
    simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 i] at g
    rw [show clock (i+1)=clock i+324 by unfold clock;omega,
      show index (i+1)=index i-174 by unfold index;omega,reg]
    exact g

/-- The rows at a single stage, including the two preloads observed
at the same instant and the complete first nonlinear gate frame. -/
structure Trace (s : Row) (i t : Nat) (x y z : Bool) : Prop where
  gate : NorSweep.Gate (cell s (t+36)) (left i+339) (!x) false
  answer : cell s (t+37) (left i+338) = x
  data : cell s (t+266) (left i) = z
  oldP : cell s (t+267) (left i) = !z
  oldR : cell s (t+267) (left i+4) = x
  frame : Has (cell s (t+277)) (left i) 11 (context x y z)

theorem initial (p : Program) (s : Bool) (i : Nat) :
    Trace (seed p s) i (clock i) (reg p s i) (p i).2 (p i).1 := by
  have a := ready p s i
  obtain ⟨g,u⟩ := source a
  obtain ⟨e,f,k⟩ := preload a (reg p s i)
  have q := window a (reg p s i)
  simp only [unchanged a,← run_add,Nat.zero_add] at g u e f k q
  have eq : left i+↑(clock i) = index i-393 := by unfold left index clock;omega
  constructor
  · constructor <;> rw [cell]
    · rw [show left i+339-1+↑(clock i+36:Nat)=index i-18-1 by omega];exact g.high
    · rw [show left i+339+↑(clock i+36:Nat)=index i-18 by omega];exact g.op
    rw [show left i+339+1+↑(clock i+36:Nat)=index i-18+1 by omega];exact g.data
  · rw [cell,show left i+338+↑(clock i+37:Nat)=index i-18 by omega];exact u
  · rw [cell,show left i+↑(clock i+266:Nat)=index i-127 by omega];exact e
  · rw [cell,show left i+↑(clock i+267:Nat)=index i-126 by omega];exact f
  · rw [cell,show left i+4+↑(clock i+267:Nat)=index i-122 by omega];exact k
  intro j hj
  rw [cell,show left i+↑j+↑(clock i+277:Nat)=index i-116+↑j by omega]
  exact q j hj

variable {r : Row} {i t : Nat} {x y z : Bool}

theorem Trace.full (h : Trace r i t x y z) :
    let a := left i
    view (cell r (t+277)) a = first x y z ∧
    view (cell r (t+279)) a = update (first x y z) ∧
    mode (cell r (t+279)) a = (!x || y) ∧
    cell r (t+281) a = (z ^^ (x && y)) ∧
    cell r (t+282) a = !z := by
  have e := normal h.frame
  rw [← Writeback.step_rows,← Writeback.step_rows,← Writeback.step_rows] at e
  exact e

theorem Trace.writes (h : Trace r i t x y z) :
    let a := left i
    let u := cell r (t+267)
    let v := cell r (t+277)
    let w := cell r (t+279)
    v a = (u a ^^ !(u (a+4))) ∧ v (a+3) = u (a+4) ∧ v (a+4) = y ∧
    w a = (v a ^^ (v (a+3) || v (a+4))) ∧
    w (a+3) = v (a+3) ∧ w (a+4) = v (a+4) ∧
    cell r (t+281) a = second (mode w a) (view w a) := by
  have g := h.full
  have b := g.1
  have c := g.2.1
  simp only [view,first,update,Three.mk.injEq] at b c
  dsimp only
  rw [b.1,b.2.1,b.2.2,c.1,c.2.1,c.2.2,h.oldP,h.oldR]
  refine ⟨by cases x <;> cases z <;> decide,rfl,rfl,rfl,rfl,rfl,?_⟩
  rw [show t+281=t+279+2 by omega,Writeback.step_rows,two_ticks]

/-- An arbitrary NOR-answer intervention changes both the first
writes and their later interactions. Even if both triples are also
changed, the next selector sees a valid NAND result and fresh tape. -/
theorem choices (p : Program) (s : Bool) (i : Nat) (b : Bool) (v u : Three) :
    let r := run (seed p s) (clock i)
    let j := index i
    let a := at37 r j b
    let q := run a 240
    let d := j-116
    a (j-18) = b ∧ run a 229 (j-127) = (p i).1 ∧
    run a 230 (j-126) = !(p i).1 ∧ run a 230 (j-122) = b ∧
    view q d = first b (p i).2 (p i).1 ∧
    view (cell (plant q d v) 2) d = update v ∧
    mode (cell (plant q d v) 2) d = enable b (p i).2 v ∧
    run (changes r j b v u) 2 (j-112) = second (enable b (p i).2 v) u ∧
    Ready (run (changes r j b v u) 45) (index (i+1))
      (nand b (p i).2) (fun k => p (k+(i+1))) := by
  intro r j a q d
  have h := ready p s i
  have g := preload h b
  have w := window h b
  have y := resume h b v u
  simp only [Nat.zero_add,Nat.add_assoc,Nat.add_comm 1 i] at g w y
  obtain ⟨c,e,f⟩ := chain w v u
  rw [show index (i+1)=index i-174 by unfold index;omega]
  refine ⟨by simp [a,at37,Forward.put],g.1,g.2.1,g.2.2,(initial_bits w).1,c,e,?_,y⟩
  have shift : plant (cell (plant q d v) 2) d u =
      NorPacket.relative (changes r j b v u) 2 := by
    funext k
    have p0 : k=d ↔ k+↑(2:Nat)=j-114 := by unfold d;omega
    have p3 : k=d+3 ↔ k+↑(2:Nat)=j-114+3 := by unfold d;omega
    have p4 : k=d+4 ↔ k+↑(2:Nat)=j-114+4 := by unfold d;omega
    simp only [plant,Forward.put,cell,NorPacket.relative,changes,p0,p3,p4]
    rfl
  change cell (plant (cell (plant q d v) 2) d u) 2 d = _ at f
  rw [shift,← NorPacket.shifted,NorPacket.relative,
    show d+↑(2+2:Nat)=j-112 by unfold d;omega] at f
  exact f

end Rule30.NandFuse
