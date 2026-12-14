import Rule30.JunctionBoundary
import Rule30.CompassExterior

/-!
Continue the first comparison with a programmable counter on the same
orbit. The extra cells are strictly behind the left defect. For a
fixed left operand k, one control half-line works for every n ≥ k.
The earlier three-way report remains valid on all pairs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Junction
open Ruler
open Motion (Left)

def program (k n : Nat) (p : Program) := wired k n (Port.prepare p)

def launch (k : Nat) := readTime k+838

def started (k : Nat) (x : Row) := shift (run x (launch k)) (-146)

variable {p : Program} {k n m : Nat}

theorem flag (k n : Nat) (p : Program) :
    let x := program k n p
    let s := time k n
    (∀ t<s, ¬stop (run x t)) ∧
    (∀ i, report (run x s) i ↔ i=verdict k n) ∧
    run x (s+4) 3=decide (k=n) :=
  compare (prepared n) (wired.difference k n _)

theorem ready (h : k≤n) (p : Program) :
    Left (run (program k n p) (readTime k)) (3-1) (Port.arm (material p 0)) :=
  wired.supply h (Port.prepare p)

theorem chosen (h : k≤n) (p : Program) :
    Active p 0 (decide (k=n)).toNat (started k (program k n p)) := by
  have a := Port.boot (j:=3) (ready h p)
  rw [program,wired.output h,Port.resumed,← run_add] at a
  exact a

theorem edited (h : k≤n) (p : Program) (b : Bool) :
    let y := run (program k n p) (readTime k)
    Active p 0 b.toNat (shift (run (Port.applyBit y 3 b) 838) (-146)) :=
  Port.boot_test (j:=3) (ready h p) b

theorem control (h : k≤n) (p : Program) (i : Nat) :
    Active p i (count p (decide (k=n)).toNat i)
      (checkpoint (started k (program k n p)) i) :=
  (chosen h p).orbit i

theorem locate (x : Row) (k i : Nat) (j : Int) :
    checkpoint (started k x) i j=run x (launch k+820*i) (-146+base i+j) := by
  rw [clock,started,run_add]
  have a := congrFun (move (run x (launch k)) (-146) (820*i)) (base i+j-820*i)
  rw [frame,shift,frame,
    show base i+j-820*i+↑(820*i:Nat)=base i+j by omega,
    show base i+j-820*i+ -146+↑(820*i:Nat)= -146+base i+j by omega] at a
  exact a

theorem readback (h : k≤n) (p : Program) (i : Nat) :
    let x := program k n p
    let t := launch k+820*i
    let b := -146+base i
    let c := count p (run x (readTime k) 3).toNat i
    run x t (b-1)=(!p i) ∧ run x t (b+3)=decide (c=0) ∧
    (∀ j, 0≤j → j<gap c → run x t (b+j)=stock 0 j) ∧
    (c≠0 → run x t (b+202*c-2)=false ∧ stock 0 (202*c-2)=true) := by
  have a := control h p i
  have e : run (program k n p) (readTime k) 3=decide (k=n) := wired.output h _
  dsimp only
  rw [e]
  have r := a.command
  have z := a.1.zero
  rw [locate,show -146+base i+ -1= -146+base i-1 by omega] at r
  rw [locate] at z
  refine ⟨r,z,fun j hj lt => ?_,fun ne => ?_⟩
  · rw [← locate,a.1.1 j hj lt]
  have u := a.1.positive ne
  rw [locate,show -146+base i+(202*↑(count p (decide (k=n)).toNat i)-2)=
    -146+base i+202*↑(count p (decide (k=n)).toNat i)-2 by omega] at u
  exact u

theorem same_program (k n m : Nat) (p : Program) (j : Int) (neg : j<0) :
    program k n p j=program k m p j := by
  by_cases e : j<leftSite k
  · exact (supplyAt k).fixed _ _ _ _ e
  simp only [program,wired,RaySupply.Supply.load,supplyAt,if_neg e,input,westRow]
  rw [if_neg (show ¬(606*(n:Int)≤j ∧ j<606*n+31) by omega),
      if_neg (show ¬(606*(m:Int)≤j ∧ j<606*m+31) by omega)]

theorem right (k n : Nat) (p : Program) (j : Int) (lo : 606*n+31≤j) :
    program k n p j=stock 0 j := by
  exact ((wired.difference k n (Port.prepare p)).2 j (by unfold leftSite;omega)).trans
    (if_neg (show ¬(606*(n:Int)≤j ∧ j<606*n+31) by omega))

/-- A finite program has a left period of 101. Its phase is independent of
the length or contents of the program, and of both operands. -/
def margin (k m : Nat) : Int := 4141*k+988+20620*m+24*launch k

theorem left (f : Ends p m) (k n : Nat) (j : Int) (lt : j< -margin k m) :
    program k n p j=stock 0 (j-93) := by
  have a : Port.Ready (decide (k=k)).toNat (material p 0)
      (started k (program k k p)) := chosen (Nat.le_refl k) p
  unfold margin at lt
  rw [same_program k n k p j (by omega)]
  let x := program k k p
  have recovers (u : Int) (hu : u< -4141*k-1081-20620*m) :
      frame (shift x 93) (launch k) u=stock (launch k) u := by
    rw [move,shift,frame]
    have d := a.tail f (u+4141*k+1081) (by omega)
    rw [started,shift,show u+4141*k+1081+ -146=u+93+launch k by
      unfold launch readTime;omega] at d
    rw [show x=program k k p by rfl,d,stock,stock]
    apply bit.same
    unfold launch readTime
    omega
  have b := recover_left _ _ _ recovers (j-93) (by omega)
  rwa [shift,Int.sub_add_cancel] at b

end Rule30.Rotor.Front.Pair.Compass.Junction
